module

public import SharpTails.JumpConsequencesLaw

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Real MeasureTheory

variable {I Ω : Type} [DecidableEq I] [MeasurableSpace Ω] {d : ℕ}
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {y z : I → Fin d → ℕ} {lo hi : I → ℝ}
  {V C₀ ζ R₁ : ℝ} {s : Fin d → ℕ} {X : Ω → ℕ → Fin d → ℕ}
  {L : Ω → ℕ → I} {U : Ω → ℕ → WithTop ℝ} {k : Ω → ℝ → I → ℝ}

/- Absorb the factor two at unit volume as well. -/
theorem jump_radius (R₁ ζ a b : ℝ) (hζ : ζ < 1) (ha : 0 < a) (hb : 0 < b) :
    ∃ R : ℝ, R₁ ≤ R ∧ ∀ V : ℝ, 1 ≤ V →
      (1 + exp (a*V)) * exp (-(1-ζ) * (V*R*log R)) ≤ exp (-b*V) := by
  let R := max R₁ (max (exp 1) ((a+b+1)/(1-ζ)))
  have er : exp 1 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have rp := (exp_pos 1).trans_le er
  have bound : a+b+1 ≤ R*(1-ζ) :=
    (div_le_iff₀ (sub_pos.mpr hζ)).mp ((le_max_right _ _).trans (le_max_right _ _))
  have bound' : a+b+1 ≤ R*(1-ζ)*log R :=
    bound.trans (le_mul_of_one_le_right (by linarith) ((le_log_iff_exp_le rp).mpr er))
  refine ⟨R,le_max_left _ _,?_⟩
  intro V hV
  have v : 0 < V := by linarith
  have cost : 1 + exp (a*V) ≤ exp (V+a*V) := by
    rw [exp_add]
    have h : 1 ≤ exp (a*V) := one_le_exp_iff.mpr (mul_pos ha v).le
    have h' : 2 ≤ exp V := by linarith [add_one_le_exp V]
    linarith [mul_le_mul_of_nonneg_right h' (exp_pos (a*V)).le]
  refine (mul_le_mul_of_nonneg_right cost (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right bound' v.le]

theorem JumpLaw.nonexplosion (law : JumpLaw μ y z lo hi V s X L U k)
    (est : JumpEstimate y z lo hi C₀ ζ R₁) (hr : 1 ≤ R₁) (hζ : ζ < 1)
    (hV : 1 ≤ V) (hs : (countStock s : ℝ) ≤ C₀ * V) :
    ∀ᵐ ω ∂μ, jumpNonexplosive (U ω) := by
  have finite : ∀ᵐ ω ∂μ, ∀ m : ℕ, ∃ j, ((m:ℝ) : WithTop ℝ) < U ω j := by
    rw [ae_all_iff]
    intro m
    rw [ae_iff,← measureReal_eq_zero_iff]
    apply le_antisymm _ measureReal_nonneg
    by_contra! pos
    let A := {ω | ∀ j, U ω j ≤ ((m:ℝ) : WithTop ℝ)}
    let p := μ.real A
    change 0 < p at pos
    let a := (m:ℝ)+1
    let b := |log p|+1
    have ha : 0 < a := by unfold a; positivity
    have hb : 0 < b := by unfold b; positivity
    obtain ⟨R,hR,cost⟩ := jump_radius R₁ ζ a b hζ ha hb
    have time : (m:ℝ) ≤ exp (a*V) := by
      have := le_mul_of_one_le_right ha.le hV
      linarith [add_one_le_exp (a*V),show (m:ℝ) ≤ a by unfold a; linarith]
    have incl : A ⊆ jumpHit V R (exp (a*V)) X U := by
      refine Set.Subset.trans ?_ (law.accumulation (hr.trans hR) (exp_pos _).le)
      intro ω hω j
      exact (hω j).trans (WithTop.coe_le_coe.mpr time)
    have le : p ≤ exp (-b*V) := (measureReal_mono incl).trans
      ((law.hit est hr hV hR (exp_pos _).le hs).trans ((min_le_right _ _).trans (cost V hV)))
    have lt : -b*V < log p := by
      have h := le_mul_of_one_le_right hb.le hV
      have : -b < log p := by unfold b; linarith [neg_le_abs (log p)]
      linarith
    exact le.not_gt ((exp_lt_exp.mpr lt).trans_eq (exp_log pos))
  filter_upwards [finite] with ω h
  intro H
  obtain ⟨m,hm⟩ := exists_nat_gt H
  obtain ⟨j,hj⟩ := h m
  exact ⟨j,fun i hi => ((WithTop.coe_lt_coe.mpr hm).trans hj).trans_le (law.1 ω hi)⟩

end SharpTailsProofs

end
