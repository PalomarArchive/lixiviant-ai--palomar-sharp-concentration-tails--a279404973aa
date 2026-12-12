module

public import SharpTails.JumpMass
public import Mathlib.Tactic.FieldSimp

/-! Reserve correction for the fixed-degree lift. -/

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset Real

/-- Weight of the three reserve species at original count m, source size i. -/
def jumpRes (q N Z m i : ℕ) : ℝ :=
  (((N-m).descFactorial (q-i) : ℝ))^2 * ((Z+m).descFactorial i : ℝ)

/-- Correction that turns the reserve weight into the exact power of the volume. -/
def jumpCorr (q N Z m i : ℕ) (V : ℝ) : ℝ :=
  jumpRes q N Z m i * V^i / (N : ℝ)^(2*q)

private theorem lowerFall (n k : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ≤ b * ((n : ℝ) - k)) : a^k ≤ b^k * (n.descFactorial k : ℝ) := by
  have hn : (n : ℝ) - k ≤ ((n+1-k : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show n ≤ n + 1 - k + k by omega)
  calc
    _ ≤ (b * ((n + 1 - k : ℕ) : ℝ)) ^ k :=
      pow_le_pow_left₀ ha (h.trans (mul_le_mul_of_nonneg_left hn hb)) _
    _ ≤ _ := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast Nat.pow_sub_le_descFactorial n k

private theorem powerSplit (q i : ℕ) (hi : i ≤ q) (x : ℝ) :
    x ^ (2*q) = (x ^ (q-i))^2 * (x^2)^i := by
  rw [← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  omega

theorem reserveRoom {q N m : ℕ} {V R : ℝ} (hV : 1 ≤ V) (hR : 1 ≤ R)
    (hq : (q : ℝ) ≤ R) (hN : N = ⌈8 * R * V⌉₊) (hm : m ≤ ⌊R * V + q⌋₊) :
    2*(m+q) ≤ N ∧ (N : ℝ) ≥ V ∧ 8 * (R*V) ≤ N := by
  have hv : 0 < V := by linarith
  have hr : 0 < R := by linarith
  have hh : 8 * R * V ≤ (N : ℝ) := by rw [hN]; exact Nat.le_ceil _
  have hmr : (m : ℝ) ≤ R * V + q := (Nat.le_floor_iff (by positivity)).mp hm
  have hrq : (q : ℝ) ≤ R * V := by nlinarith
  refine ⟨?_, by nlinarith, by linarith⟩
  exact_mod_cast (show (2:ℝ) * (m+q) ≤ N by nlinarith)

theorem reserveCorr_bounds {q N Z m i : ℕ} {V R : ℝ} (hV : 1 ≤ V) (hR : 1 ≤ R)
    (hq : (q : ℝ) ≤ R) (hN : N = ⌈8 * R * V⌉₊) (hZ : Z = ⌈(N : ℝ)^2/V⌉₊)
    (hm : m ≤ ⌊R * V + q⌋₊) (hi : i ≤ q) :
    1 / (2:ℝ)^(2*q) ≤ jumpCorr q N Z m i V ∧ jumpCorr q N Z m i V ≤ 2^q := by
  obtain ⟨hrm,hNV,hX⟩ := reserveRoom hV hR hq hN hm
  have hv : 0 < V := by linarith
  have hn : 0 < (N : ℝ) := by linarith
  have hn8 : (8:ℝ) ≤ N := by nlinarith
  have hn2 : (N : ℝ) * V ≤ (N : ℝ)^2 := by nlinarith
  have hzl : (N : ℝ)^2 ≤ Z * V := by
    rw [hZ]
    exact (div_le_iff₀ hv).mp (Nat.le_ceil _)
  have hzu : (Z : ℝ) * V ≤ (N : ℝ)^2 + V := by
    have hz : (Z : ℝ) ≤ (N : ℝ)^2 / V + 1 := by
      rw [hZ]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    simpa only [add_mul, one_mul, div_mul_cancel₀ _ hv.ne'] using
      mul_le_mul_of_nonneg_right hz hv.le
  have hmN : (m : ℝ) + 1 ≤ N := by
    have : 2*(m : ℝ) ≤ N := by exact_mod_cast (show 2*m ≤ N by omega)
    linarith
  have hiN : 2*(i : ℝ) ≤ N := by exact_mod_cast (show 2*i ≤ N by omega)
  have hN₁ : (N : ℝ)^(q-i) ≤ 2^(q-i) * ((N-m).descFactorial (q-i) : ℝ) := by
    apply lowerFall _ _ _ _ hn.le (by norm_num)
    rw [Nat.cast_sub (show m ≤ N by omega), Nat.cast_sub hi]
    have h : (2:ℝ)*(m+q) ≤ N := by exact_mod_cast hrm
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have hZ₁ : ((N : ℝ)^2)^i ≤ ((2:ℝ)^2*V)^i * ((Z+m).descFactorial i : ℝ) := by
    apply lowerFall _ _ _ _ (by positivity) (by positivity)
    rw [Nat.cast_add]
    linarith only [hzl, hn2, mul_le_mul_of_nonneg_right hiN hv.le,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hv.le, sq_nonneg (N : ℝ)]
  have hN₂ : ((N-m).descFactorial (q-i) : ℝ) ≤ (N : ℝ)^(q-i) := by
    exact_mod_cast (Nat.descFactorial_le_pow (N-m) (q-i)).trans
      (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  have hZ₂ : ((Z+m).descFactorial i : ℝ) * V^i ≤ (2 * (N : ℝ)^2)^i := by
    apply (mul_le_mul_of_nonneg_right (show ((Z+m).descFactorial i : ℝ) ≤
      ((Z+m : ℕ) : ℝ)^i by exact_mod_cast Nat.descFactorial_le_pow _ _) (by positivity : 0 ≤ V^i)).trans
    rw [← mul_pow, Nat.cast_add]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  unfold jumpCorr jumpRes
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, powerSplit q i hi (N:ℝ)]
    apply (mul_le_mul (pow_le_pow_left₀ (by positivity) hN₁ 2) hZ₁ (by positivity) (by positivity)).trans
    rw [powerSplit q i hi (2:ℝ), mul_pow ((2:ℝ)^2)]
    exact le_of_eq (by ring)
  · rw [div_le_iff₀ (by positivity), mul_assoc, powerSplit q i hi (N:ℝ)]
    apply (mul_le_mul (pow_le_pow_left₀ (by positivity) hN₂ 2) hZ₂ (by positivity) (by positivity)).trans
    rw [mul_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (by positivity)

end SharpTailsProofs

end
