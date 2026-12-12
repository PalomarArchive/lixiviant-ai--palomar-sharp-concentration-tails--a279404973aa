module

public import SharpTails.JumpEvent

/-!
# From stopped comparisons to the original jump sequence

Time zero records the initial stock. A finite sequence is padded by top
times after the last jump. Infinite sequences may accumulate in finite
time. A localized law supplies a finite stopped sample for each fixed
box and deadline. No common bound on the lengths is required.
-/

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Real MeasureTheory

/-- A localized marked jump law with stock X, label L, time U and rate coefficients k.
The initial stock is recorded at index zero, and top times represent unused entries.
For each finite radius and deadline there is a compensated finite prefix, ending
at a crossing or after all jumps through the deadline have been included.
The global sequence is allowed to accumulate in finite time. -/
def JumpLaw {Ω I : Type} [MeasurableSpace Ω] [DecidableEq I] {d : ℕ}
    (μ : Measure Ω) (y z : I → Fin d → ℕ) (lo hi : I → ℝ) (V : ℝ)
    (s : Fin d → ℕ) (X : Ω → ℕ → Fin d → ℕ) (L : Ω → ℕ → I)
    (U : Ω → ℕ → WithTop ℝ) (k : Ω → ℝ → I → ℝ) : Prop :=
  (∀ ω, Monotone (U ω)) ∧
  ∀ R H : ℝ, 1 ≤ R → 0 ≤ H →
    ∃ (n : Ω → ℕ) (T : Ω → ℕ → ℝ),
      StoppedMassAction μ y z lo hi V R H s n X L T k ∧
      (∀ ω, ∀ j ≤ n ω, U ω j = ↑(T ω j)) ∧
      ∀ ω, V*R ≤ countStock (X ω (n ω)) ∨ (H : WithTop ℝ) < U ω (n ω+1)

/-- The stock reaches the count threshold by the deadline, possibly at time zero. -/
def jumpHit {Ω : Type} {d : ℕ} (V R H : ℝ) (X : Ω → ℕ → Fin d → ℕ) (U : Ω → ℕ → WithTop ℝ) : Set Ω :=
  {ω | ∃ j, U ω j ≤ (H : WithTop ℝ) ∧ V*R ≤ countStock (X ω j)}

/-- Only finitely many jumps occur through each finite deadline. -/
def jumpNonexplosive (U : ℕ → WithTop ℝ) : Prop :=
  ∀ H : ℝ, ∃ n, ∀ j ≥ n, (H : WithTop ℝ) < U j

variable {I Ω : Type} [DecidableEq I] [MeasurableSpace Ω] {d : ℕ}

/- The precise stopped-event conclusion of uniform_jump_event. -/
def JumpEstimate (y z : I → Fin d → ℕ) (lo hi : I → ℝ) (C₀ ζ R₁ : ℝ) : Prop :=
  ∀ V R H : ℝ, 1 ≤ V → R₁ ≤ R → 0 ≤ H →
    ∀ (s : Fin d → ℕ), (countStock s : ℝ) ≤ C₀ * V →
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (n : Ω → ℕ) (X : Ω → ℕ → Fin d → ℕ) (L : Ω → ℕ → I) (T : Ω → ℕ → ℝ)
      (k : Ω → ℝ → I → ℝ), StoppedMassAction μ y z lo hi V R H s n X L T k →
      μ.real {ω | ∃ j ≤ n ω, V * R ≤ countStock (X ω j)} ≤
        min 1 ((1+H) * exp (-(1-ζ) * (V * R * log R)))

variable {μ : Measure Ω} {y z : I → Fin d → ℕ} {lo hi : I → ℝ}
  {V R H C₀ ζ R₁ : ℝ} {s : Fin d → ℕ} {X : Ω → ℕ → Fin d → ℕ}
  {L : Ω → ℕ → I} {U : Ω → ℕ → WithTop ℝ} {k : Ω → ℝ → I → ℝ}

theorem JumpLaw.truncate (law : JumpLaw μ y z lo hi V s X L U k)
    (hR : 1 ≤ R) (hH : 0 ≤ H) :
    ∃ (n : Ω → ℕ) (T : Ω → ℕ → ℝ),
      StoppedMassAction μ y z lo hi V R H s n X L T k ∧
      jumpHit V R H X U = {ω | ∃ j ≤ n ω, V * R ≤ countStock (X ω j)} := by
  obtain ⟨n,T,h,hT,stop⟩ := law.2 R H hR hH
  refine ⟨n,T,h,?_⟩
  have time := h.2.2.2.2.2.2.1
  ext ω
  constructor
  · rintro ⟨j,hj,c⟩
    by_cases le : j ≤ n ω
    · exact ⟨j,le,c⟩
    exact ⟨n ω,le_rfl,(stop ω).resolve_right
      (not_lt.mpr ((law.1 ω (Nat.lt_of_not_ge le)).trans hj))⟩
  rintro ⟨j,hj,c⟩
  refine ⟨j,?_,c⟩
  rw [hT ω j hj,WithTop.coe_le_coe]
  exact (time ω j hj).2.1.trans (time ω j hj).2.2

theorem JumpLaw.hit [IsProbabilityMeasure μ] (law : JumpLaw μ y z lo hi V s X L U k)
    (est : JumpEstimate y z lo hi C₀ ζ R₁) (hr : 1 ≤ R₁)
    (hV : 1 ≤ V) (hR : R₁ ≤ R) (hH : 0 ≤ H) (hs : (countStock s : ℝ) ≤ C₀ * V) :
    μ.real (jumpHit V R H X U) ≤ min 1 ((1+H) * exp (-(1-ζ) * (V * R * log R))) := by
  obtain ⟨n,T,h,eq⟩ := law.truncate (hr.trans hR) hH
  rw [eq]
  exact est V R H hV hR hH s hs μ n X L T k h

theorem JumpLaw.accumulation (law : JumpLaw μ y z lo hi V s X L U k)
    (hR : 1 ≤ R) (hH : 0 ≤ H) :
    {ω | ∀ j, U ω j ≤ (H : WithTop ℝ)} ⊆ jumpHit V R H X U := by
  obtain ⟨n,_,_,_,stop⟩ := law.2 R H hR hH
  exact fun ω h => ⟨n ω,h _,(stop ω).resolve_right (not_lt.mpr (h _))⟩

end SharpTailsProofs

end
