module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Geometric majorant for the stationary correction

Only the ratio at the threshold needs checking. Cross multiplication controls
all later ratios, so the unreflected distribution can be normalized exactly.
-/

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset

private theorem ratioDecreases {V δ x y : ℝ} (hV : 2 ≤ V) (hd : 0 ≤ δ) (hd' : δ < 1)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    (1 + δ) * V * (V + 2 * y) / ((1 - δ) * (y + 1) * (2 * V + y)) ≤
    (1 + δ) * V * (V + 2 * x) / ((1 - δ) * (x + 1) * (2 * V + x)) := by
  have hv : 0 < V := by linarith
  have hy : 0 ≤ y := hx.trans hxy
  have he : 0 < 1 - δ := sub_pos.mpr hd'
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h : 0 ≤ (1 + δ) * V * (1 - δ) * (y - x) *
      (V * (y + x + 2 * V - 3) + 2 * x * y) := by
    have hu : 0 ≤ y + x + 2 * V - 3 := by linarith
    have hz : 0 ≤ y - x := sub_nonneg.mpr hxy
    positivity
  linarith only [h]

private theorem geometricTail (K : ℕ) (w : ℕ → ℝ) (ρ : ℝ) (hw : ∀ n, 0 < w n) (hr : ρ < 1)
    (h : ∀ n ≥ K, w (n + 1) ≤ ρ * w n) :
    Summable (fun n => w (n + K)) ∧ (∑' n, w (n + K)) ≤ w K / (1 - ρ) := by
  have hbound (N : ℕ) : (∑ n ∈ range N, w (n + K)) ≤ w K / (1 - ρ) := by
    apply (le_div_iff₀ (sub_pos.mpr hr)).mpr
    rw [sum_mul]
    calc
      _ ≤ ∑ n ∈ range N, (w (n + K) - w (n + 1 + K)) := by
        apply sum_le_sum
        intro n _
        rw [show n + 1 + K = n + K + 1 by omega]
        linarith only [h (n + K) (by omega)]
      _ ≤ w K := by
        rw [sum_range_sub' (fun n => w (n + K)), zero_add]
        exact sub_le_self _ (hw _).le
  exact ⟨summable_of_sum_range_le (fun n => (hw _).le) hbound,
    Real.tsum_le_of_sum_range_le (fun n => (hw _).le) hbound⟩

/-- Section 9.1. For V ≥ 2, 0 ≤ δ < 1 and w(0) = 1 use the adverse recursion.
If the ratio at K > 0 is below one, w is summable. The normalized mean of any
profile nonnegative through K and held constant thereafter is bounded by the
finite sum with geometric remainder below. Comparison with survivors is external. -/
theorem stationary_majorant (K : ℕ) (V δ ρ : ℝ) (w S : ℕ → ℝ) (hK : 0 < K)
    (hV : 2 ≤ V) (hd : 0 ≤ δ) (hd' : δ < 1) (hw0 : w 0 = 1)
    (hw : ∀ n : ℕ, w (n + 1) = w n *
      ((1 + δ) * V * (V + 2 * n) / ((1 - δ) * (n + 1 : ℝ) * (2 * V + n))))
    (hρ : ρ = (1 + δ) * V * (V + 2 * K) / ((1 - δ) * (K + 1 : ℝ) * (2 * V + K)))
    (hr : ρ < 1) (hS : ∀ n ≤ K, 0 ≤ S n) :
    Summable w ∧
    (∑' n, w n * S (min n K)) / (∑' n, w n) ≤
      ((∑ n ∈ range K, w n * S n) + w K / (1 - ρ) * S K) / (∑ n ∈ range K, w n) := by
  have hv : 0 < V := by linarith
  have he : 0 < 1 - δ := sub_pos.mpr hd'
  have hp (n : ℕ) : 0 < w n := by
    induction n with
    | zero => rw [hw0]; exact zero_lt_one
    | succ n ih => rw [hw]; positivity
  have hh (n : ℕ) (hn : K ≤ n) : w (n + 1) ≤ ρ * w n := by
    rw [hw n, hρ, mul_comm _ (w n)]
    apply mul_le_mul_of_nonneg_left _ (hp n).le
    exact ratioDecreases hV hd hd' (by positivity) (by exact_mod_cast hn)
  obtain ⟨hs, ht⟩ := geometricTail K w ρ hp hr hh
  have hsum : Summable w := (summable_nat_add_iff K).mp hs
  refine ⟨hsum, ?_⟩
  have ht0 : 0 ≤ ∑' n, w (n + K) := tsum_nonneg (fun n => (hp _).le)
  have hsumS : Summable (fun n => w n * S (min n K)) := by
    apply (summable_nat_add_iff K).mp
    simp only [min_eq_right (Nat.le_add_left K _)]
    exact hs.mul_right (S K)
  have hsegment : (∑ n ∈ range K, w n * S (min n K)) = ∑ n ∈ range K, w n * S n := by
    apply sum_congr rfl
    intro n hn
    rw [min_eq_left (mem_range.mp hn).le]
  rw [← hsumS.sum_add_tsum_nat_add K, ← hsum.sum_add_tsum_nat_add K, hsegment]
  simp only [min_eq_right (Nat.le_add_left K _), hs.tsum_mul_right]
  apply div_le_div₀
  · exact add_nonneg (sum_nonneg fun n hn => mul_nonneg (hp n).le (hS n (mem_range.mp hn).le))
      (mul_nonneg (ht0.trans ht) (hS K le_rfl))
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (hS K le_rfl))
  · exact sum_pos (fun n _ => hp n) ⟨0, mem_range.mpr hK⟩
  · exact le_add_of_nonneg_right ht0

end SharpTailsProofs

end
