module

public import SharpTails.JumpLift

/-! Exact hidden stock multiplicities on all three label groups. -/

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset Real

def jumpFall {d : Type} [Fintype d] (x y : d → ℕ) : ℝ :=
  ∏ i, ((x i).descFactorial (y i) : ℝ)

theorem jump_pad_weight {d : ℕ} (q N Z w : ℕ) (x y : Fin d → ℕ) (u v : Bool) :
    jumpFall (jumpStock q N Z w u x) (jumpPad q v y) =
      if u = v then (w : ℝ) * jumpRes q N Z (countStock x) (countStock y) * jumpFall x y
      else 0 := by
  cases u <;> cases v <;>
    simp [jumpFall, jumpStock, jumpPad, jumpRes, Fintype.prod_sum_type, Fin.prod_univ_succ,
      Nat.descFactorial_zero] <;> ring

theorem jump_switch_weight {d : ℕ} (q N Z w : ℕ) (x : Fin d → ℕ) (u v : Bool) :
    jumpFall (jumpStock q N Z w u x) (jumpSwitch q v) =
      if u = v then (if v then (Nat.factorial (2*q+1) : ℝ)
        else (Nat.factorial (2*q) : ℝ) * (w + 1)) else 0 := by
  cases u <;> cases v <;>
    simp [jumpFall, jumpStock, jumpSwitch, Fintype.prod_sum_type, Fin.prod_univ_succ,
      Nat.descFactorial_self, Nat.descFactorial_zero]
  rw [Nat.descFactorial_eq_div]
  · simp
  · omega

theorem jump_fall_zero {d : ℕ} (x : Fin d → ℕ) : jumpFall x 0 = 1 := by
  simp [jumpFall, Nat.descFactorial_zero]

theorem jump_fall_unit {d : ℕ} (x : Fin d → ℕ) (i : Fin d) :
    jumpFall x (Pi.single i 1) = x i := by
  unfold jumpFall
  rw [prod_eq_single_of_mem i (mem_univ _)]
  · simp
  · intro j _ h
    simp [h, Nat.descFactorial_zero]

theorem jump_fall_disabled {d : Type} [Fintype d] (x y : d → ℕ) (h : ¬ y ≤ x) :
    jumpFall x y = 0 := by
  change ¬ ∀ j, y j ≤ x j at h
  push Not at h
  obtain ⟨j, hj⟩ := h
  exact prod_eq_zero (mem_univ j) (by simp [Nat.descFactorial_of_lt hj])

theorem jump_unit_dec {d : ℕ} (x : Fin d → ℕ) (i : Fin d) :
    x - Pi.single i 1 = Function.update x i (x i - 1) := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

theorem jump_unit_inc {d : ℕ} (x : Fin d → ℕ) (i : Fin d) :
    x + Pi.single i 1 = Function.update x i (x i + 1) := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

theorem jump_single_le {d : ℕ} (x : Fin d → ℕ) (i : Fin d) (h : x i ≠ 0) :
    Pi.single i 1 ≤ x := by
  intro j
  by_cases he : j = i
  · subst j
    simp
    omega
  · simp [he]

theorem jump_factor {d : ℕ} {q N Z w : ℕ} {V : ℝ} (x y : Fin d → ℕ) (a : ℝ)
    (hV : 0 < V) (hN : 0 < (N : ℝ))
    (hc : 0 < jumpCorr q N Z (countStock x) (countStock y) V) :
    a / jumpCorr q N Z (countStock x) (countStock y) V *
      (w * jumpRes q N Z (countStock x) (countStock y) * jumpFall x y) =
    (w * (N : ℝ)^(2*q) / V) * (a * jumpScale V x y) := by
  let p := jumpRes q N Z (countStock x) (countStock y)
  have hp : 0 < p := by
    apply lt_of_not_ge
    intro h
    exact not_le.mpr hc (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg h (pow_pos hV _).le) (pow_pos hN _).le)
  change a / (p * V^(countStock y) / N^(2*q)) * (w*p*jumpFall x y) = _
  unfold jumpScale jumpFall
  field_simp

end SharpTailsProofs

end
