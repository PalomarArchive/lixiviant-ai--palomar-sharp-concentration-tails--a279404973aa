module

public import SharpTails.JumpMass
public import SharpTails.JumpIntensity
public import SharpTails.Process
public import SharpTails.Onset

/-!
# Uniform first crossing for mass action

Use only the ordinary compensator identity on the stopped marked process.
All finite state cutoffs, overshoot, polynomial rate and discount estimates
are derived here. The deterministic two-mode test is a separate input.
-/

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset Real MeasureTheory

/-- A stopped mass-action law. A sample lists its finite jumps, pre-jump holding
times, and label coefficient functions k. At jump j the enabled arrow L j is
executed at T (j+1). The last interval ends at the first crossing or H. For
each source and label on each deterministic interval, the count and integral
of the actual intensity are integrable with equal expectation. This is the
first-moment consequence of compensation used here; no Markov property is
required. Unused coordinates of each path are padded measurably. -/
def StoppedMassAction {Ω I : Type} [MeasurableSpace Ω] [DecidableEq I] {d : ℕ}
    (μ : Measure Ω) (y z : I → Fin d → ℕ) (lo hi : I → ℝ) (V R H : ℝ)
    (s : Fin d → ℕ) (n : Ω → ℕ) (X : Ω → ℕ → Fin d → ℕ) (L : Ω → ℕ → I)
    (T : Ω → ℕ → ℝ) (k : Ω → ℝ → I → ℝ) : Prop :=
  Measurable n ∧ (∀ j x, MeasurableSet {ω | x = X ω j}) ∧
  (∀ j i, MeasurableSet {ω | i = L ω j}) ∧ (∀ j, Measurable fun ω => T ω j) ∧
  (∀ ω, X ω 0 = s ∧ T ω 0 = 0) ∧
  (∀ ω, ∀ j < n ω, (countStock (X ω j) : ℝ) < V*R ∧ y (L ω j) ≤ X ω j ∧
    X ω (j+1) = jumpDest y z (X ω j) (L ω j) ∧ T ω j < T ω (j+1)) ∧
  (∀ ω, ∀ j ≤ n ω, 0 ≤ T ω j ∧ T ω j ≤ T ω (j+1) ∧ T ω (j+1) ≤ H) ∧
  (∀ ω, T ω (n ω + 1) =
    if V*R ≤ countStock (X ω (n ω)) then T ω (n ω) else H) ∧
  (∀ ω t i, 0 ≤ t → lo i ≤ k ω t i ∧ k ω t i ≤ hi i) ∧
  (∀ ω i a b, 0 ≤ a → a ≤ b → IntervalIntegrable (fun t => k ω t i) volume a b) ∧
  ∀ x, (countStock x : ℝ) < V*R → ∀ i a b, 0 ≤ a → a ≤ b →
    let Z := fun ω => jumpExposure x (n ω) (X ω) (T ω)
      (fun t => jumpRate V y (k ω t) x i) a b
    let J := fun ω => markedBetween x i (n ω) (X ω) (L ω) (T ω) a b
    Integrable Z μ ∧ Integrable J μ ∧ (∫ ω, J ω ∂μ) = ∫ ω, Z ω ∂μ

/-- The two normalized rows restricted to stocks through the overshoot cap.
These are deterministic tests, simultaneously valid for the whole rate box. -/
def JumpRows {I : Type} [Fintype I] {d : ℕ} (q : ℕ)
    (y z : I → Fin d → ℕ) (lo hi : I → ℝ) (V R H θ : ℝ) : Prop :=
  let w : ℝ := ⌈1 + H⌉₊
  let N : ℝ := ⌈8 * R * V⌉₊
  let K := ⌊R * V + q⌋₊
  let c := (Nat.factorial (2*q+1) : ℝ) * V / (w * N^(2*q))
  let r := (Nat.factorial (2*q) : ℝ) * (w + 1) * V / (w * N^(2*q))
  ∃ D E : (Fin d → ℕ) → ℝ, (∀ x, 0 < D x) ∧ (∀ x, 0 < E x) ∧
    (∀ rate : (Fin d → ℕ) → I → ℝ,
      (∀ x i, jumpRate V y lo x i ≤ rate x i ∧ rate x i ≤ jumpRate V y hi x i) →
      ∀ x, countStock x ≤ K → drift rate (jumpDest y z) D x + c * (E x - D x) ≤ 0) ∧
    ResetGenerator D E K (R*V) r (exp (θ * log R))

/-- Uniform crossing from the two deterministic mode tests. The threshold
is chosen before the volume, horizon, initial state, probability space and
history-dependent rates. The process input is ordinary mass-action compensation.
The simulation and reset tests are supplied, with their exact switch rates. -/
theorem uniform_jump_event {I : Type} [Fintype I] [DecidableEq I] {d : ℕ}
    (q : ℕ) (y z : I → Fin d → ℕ) (lo hi : I → ℝ) (C C₀ ζ θ R₀ : ℝ)
    (hq : 1 ≤ q) (hy : ∀ i, countStock (y i) ≤ q) (hz : ∀ i, countStock (z i) ≤ q)
    (hC : 0 ≤ C) (hk : ∀ i, 0 ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ C)
    (hζ : 0 < ζ) (hζ' : ζ < 1) (hθ : 1 - ζ / 4 ≤ θ) (hθ' : θ ≤ 1)
    (rows : ∀ V R H : ℝ, 1 ≤ V → R₀ ≤ R → 0 ≤ H → JumpRows q y z lo hi V R H θ) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ V R H : ℝ, 1 ≤ V → R₁ ≤ R → 0 ≤ H →
      ∀ (s : Fin d → ℕ), (countStock s : ℝ) ≤ C₀ * V →
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (n : Ω → ℕ) (X : Ω → ℕ → Fin d → ℕ) (L : Ω → ℕ → I) (T : Ω → ℕ → ℝ)
        (k : Ω → ℝ → I → ℝ), StoppedMassAction μ y z lo hi V R H s n X L T k →
        μ.real {ω | ∃ j ≤ n ω, V * R ≤ countStock (X ω j)} ≤
          min 1 ((1+H) * exp (-(1-ζ) * (V * R * log R))) := by
  let C' : ℝ := Fintype.card I * C * 2 ^ q
  obtain ⟨M, Y, hY, onset⟩ := uniform_onset q d C' C₀ ζ hq (by unfold C'; positivity) hζ
  let R₁ := max (max R₀ Y) (max (q : ℝ) C₀)
  have hYR : Y ≤ R₁ := le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨R₁, hY.trans hYR, ?_⟩
  intro V R H hV hR hH s hs Ω _ μ _ n X L T k hpath
  obtain ⟨hn, hX, hL, hT, hi₀, hj, ht, hstop, hbox, hInt, hcomp⟩ := hpath
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hR
  obtain ⟨hR₀, hY'⟩ := max_le_iff.mp h₁
  obtain ⟨hqR, hCR⟩ := max_le_iff.mp h₂
  have hr₁ := hY.trans hY'
  have hv : 0 < V := by linarith
  have hw := onset V H R hV hH hY'
  obtain ⟨hc, hr, hg, hcap, hbirth, hcost, hradius, hscale⟩ := hw
  obtain ⟨D, E, hd, he, sim, res⟩ := rows V R H hV hR₀ hH
  obtain ⟨A, F, hA, hF⟩ := jumpDomains (d := d) R V q
  have hks : countStock s ≤ ⌊R*V + q⌋₊ :=
    Nat.le_floor (by linarith [mul_le_mul_of_nonneg_right hCR hv.le, Nat.cast_nonneg (α := ℝ) q])
  have hend (ω : Ω) : countStock (X ω (n ω)) ≤ ⌊R*V + q⌋₊ := by
    cases heq : n ω with
    | zero => simpa only [(hi₀ ω).1] using hks
    | succ m =>
      have hstep := hj ω m (by omega)
      rw [hstep.2.2.1]
      exact jumpOvershoot y z hz _ hstep.1 _
  have hwstop (ω : Ω) :
      (X ω (n ω) ∈ A ∧ T ω (n ω + 1) = H) ∨
      (X ω (n ω) ∈ F ∧ T ω (n ω + 1) = T ω (n ω)) := by
    rw [hA, hF, hstop]
    split_ifs with h
    · exact Or.inr ⟨⟨h, hend ω⟩, rfl⟩
    · exact Or.inl ⟨not_le.mp h, rfl⟩
  have hb (x : Fin d → ℕ) (i : I) : 0 ≤ jumpRate V y lo x i ∧
      jumpRate V y lo x i ≤ jumpRate V y hi x i := by
    have hn₀ := jumpScale_nonneg hv x (y i)
    exact ⟨mul_nonneg (hk i).1 hn₀, mul_le_mul_of_nonneg_right (hk i).2.1 hn₀⟩
  refine process_crossing μ n X L T s A F (jumpDest y z) (jumpRate V y lo) (jumpRate V y hi)
    D E V R H θ ζ _ _ _ _ C₀ M hV hr₁ hH hζ hζ' hθ hθ' hc hr hg hn hX hL hT hi₀
    (fun ω j h => ⟨(hA _).mpr (hj ω j h).1, (hj ω j h).2.2⟩) ht hwstop hb
    ?_ hd he ?_ res ?_ le_rfl hbirth hcost hks hs (fun x hx => (hA x).mp hx)
    (fun x hx => (hF x).mp hx) hradius hscale
  · intro x hx i a b ha hab
    apply interval_of_compensator μ n X L T x i (fun ω t => jumpRate V y (k ω t) x i)
      _ _ hn hX hT (fun ω j h => (ht ω j h).2.1)
      (fun ω u v hu hv' => (hInt ω i u v hu hv').mul_const _) _ a b ha hab
      (hcomp x ((hA x).mp hx) i a b ha hab)
    intro ω t h
    have hn₀ := jumpScale_nonneg hv x (y i)
    exact ⟨mul_le_mul_of_nonneg_right (hbox ω t i h).1 hn₀,
      mul_le_mul_of_nonneg_right (hbox ω t i h).2 hn₀⟩
  · intro rate hrate x hx
    apply sim rate hrate x
    rcases hx with h | h
    · exact Nat.le_floor (by linarith [(hA x).mp h, Nat.cast_nonneg (α := ℝ) q])
    · exact ((hF x).mp h).2
  · intro x hx
    exact hcap _ (jumpRate_upper hV hr₁ hqR hC x y hi ((hF x).mp hx).2 hy (fun i => (hk i).2.2))

end SharpTailsProofs

end
