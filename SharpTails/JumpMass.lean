module

public import SharpTails.Network
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Mass action and confinement up to the first crossing
-/

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset Real

/-- Per-unit-coefficient mass action at volume V for input complex y. -/
def jumpScale {d : ℕ} (V : ℝ) (x y : Fin d → ℕ) : ℝ :=
  V * (∏ i, ((x i).descFactorial (y i) : ℝ)) / V ^ countStock y

/-- The vector of reaction intensities for a fixed coefficient row. -/
def jumpRate {d : ℕ} {I : Type} (V : ℝ) (y : I → Fin d → ℕ) (k : I → ℝ)
    (x : Fin d → ℕ) (i : I) : ℝ :=
  k i * jumpScale V x (y i)

/-- Destination after consuming and producing the two complexes.
The path law permits jumps only when the input is available. -/
def jumpDest {d : ℕ} {I : Type} (y z : I → Fin d → ℕ) (x : Fin d → ℕ)
    (i : I) : Fin d → ℕ := x - y i + z i

theorem jumpScale_nonneg {d : ℕ} {V : ℝ} (hV : 0 < V) (x y : Fin d → ℕ) :
    0 ≤ jumpScale V x y := by
  unfold jumpScale
  positivity

theorem jumpScale_disabled {d : ℕ} (V : ℝ) (x y : Fin d → ℕ) (h : ¬ y ≤ x) :
    jumpScale V x y = 0 := by
  change ¬ ∀ j, y j ≤ x j at h
  push Not at h
  obtain ⟨j, hj⟩ := h
  unfold jumpScale
  rw [prod_eq_zero (mem_univ j) (by simp [Nat.descFactorial_of_lt hj]), mul_zero, zero_div]

theorem jumpScale_upper {d q : ℕ} {V R : ℝ} (hV : 1 ≤ V) (hR : 1 ≤ R)
    (hq : (q : ℝ) ≤ R) (x y : Fin d → ℕ) (hx : countStock x ≤ ⌊R*V + q⌋₊)
    (hy : countStock y ≤ q) :
    jumpScale V x y ≤ V * (2 * (1 + R)) ^ q := by
  have hv : 0 < V := by linarith
  have hr : 0 < R := by linarith
  have htot : (countStock x : ℝ) ≤ R*V + q := (Nat.le_floor_iff (by positivity)).mp hx
  have hprod : (∏ j, ((x j).descFactorial (y j) : ℝ)) ≤
      (2 * (1 + R) * V) ^ countStock y := by
    unfold countStock
    rw [← Finset.prod_pow_eq_pow_sum]
    apply prod_le_prod₀ (fun j _ => by positivity)
    intro j _
    have hj : (x j : ℝ) ≤ countStock x := by
      exact_mod_cast (single_le_sum (f := x) (fun i _ => Nat.zero_le _) (mem_univ j))
    have hl : (x j : ℝ) ≤ 2 * (1 + R) * V := by nlinarith
    apply (show ((x j).descFactorial (y j) : ℝ) ≤ (x j : ℝ) ^ y j by
      exact_mod_cast Nat.descFactorial_le_pow _ _).trans
    exact pow_le_pow_left₀ (by positivity) hl _
  unfold jumpScale
  rw [div_le_iff₀ (by positivity)]
  rw [mul_pow] at hprod
  have hpow := pow_le_pow_right₀ (show 1 ≤ 2 * (1 + R) by linarith) hy
  apply (mul_le_mul_of_nonneg_left hprod hv.le).trans
  rw [← mul_assoc]
  gcongr

theorem jumpRate_upper {d q : ℕ} {I : Type} [Fintype I] {V R C : ℝ}
    (hV : 1 ≤ V) (hR : 1 ≤ R) (hq : (q : ℝ) ≤ R) (hC : 0 ≤ C)
    (x : Fin d → ℕ) (y : I → Fin d → ℕ) (k : I → ℝ)
    (hx : countStock x ≤ ⌊R*V + q⌋₊) (hy : ∀ i, countStock (y i) ≤ q)
    (hk : ∀ i, k i ≤ C) :
    (∑ i, jumpRate V y k x i) ≤ (Fintype.card I * C * 2 ^ q) * V * (1 + R)^q := by
  calc
    _ ≤ ∑ _i : I, C * (V * (2 * (1 + R))^q) := by
      apply sum_le_sum
      intro i _
      exact mul_le_mul (hk i) (jumpScale_upper hV hR hq x _ hx (hy i))
        (jumpScale_nonneg (by linarith) _ _) hC
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_pow]; ring

private def countBox (d K : ℕ) : Finset (Fin d → ℕ) :=
  univ.image (fun y : Fin d → Fin (K+1) => fun j => (y j : ℕ))

private theorem countBox_mem {d K : ℕ} {x : Fin d → ℕ} (hx : countStock x ≤ K) :
    x ∈ countBox d K := by
  have h (j : Fin d) : x j < K + 1 := Nat.lt_succ_of_le
    ((single_le_sum (f := x) (fun i _ => Nat.zero_le _) (mem_univ j)).trans hx)
  exact mem_image.mpr ⟨fun j => ⟨x j, h j⟩, mem_univ _, rfl⟩

theorem jumpDomains {d : ℕ} (R V : ℝ) (q : ℕ) :
    ∃ A F : Finset (Fin d → ℕ),
      (∀ x, x ∈ A ↔ (countStock x : ℝ) < V*R) ∧
      (∀ x, x ∈ F ↔ V*R ≤ countStock x ∧ countStock x ≤ ⌊R*V + q⌋₊) := by
  let B := countBox d ⌊R*V + q⌋₊
  refine ⟨B.filter (fun x => (countStock x : ℝ) < V*R),
    B.filter (fun x => V*R ≤ countStock x ∧ countStock x ≤ ⌊R*V + q⌋₊), ?_, ?_⟩
  · intro x
    rw [mem_filter]
    refine and_iff_right_of_imp ?_
    intro hx
    exact countBox_mem (Nat.le_floor (by linarith [Nat.cast_nonneg (α := ℝ) q]))
  · intro x
    rw [mem_filter]
    refine and_iff_right_of_imp ?_
    exact fun h => countBox_mem h.2

theorem jumpOvershoot {d q : ℕ} {I : Type} {V R : ℝ} (y z : I → Fin d → ℕ)
    (hz : ∀ i, countStock (z i) ≤ q) (x : Fin d → ℕ) (hx : (countStock x : ℝ) < V * R)
    (i : I) : countStock (jumpDest y z x i) ≤ ⌊R*V + q⌋₊ := by
  have h : countStock (jumpDest y z x i) ≤ countStock x + countStock (z i) := by
    unfold countStock jumpDest
    rw [← Finset.sum_add_distrib]
    apply sum_le_sum
    intro j _
    exact Nat.add_le_add_right (Nat.sub_le _ _) _
  apply Nat.le_floor
  have hr : (countStock (jumpDest y z x i) : ℝ) ≤ countStock x + (q : ℝ) := by
    exact_mod_cast h.trans (Nat.add_le_add_left (hz i) _)
  linarith

end SharpTailsProofs

end
