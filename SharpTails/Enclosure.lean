module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Occupation bounds at a finite count threshold

The same summation by parts gives the two enclosures. Only the lower bound
requires the adverse chain's exact cut equations and a bound on residual mass.
-/

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset

private theorem weightIdentities (K : ℕ) (b d w D : ℕ → ℝ)
    (hb : ∀ n < K, 0 < b n) (hw : ∀ n ≤ K, 0 < w n) (hd : d 0 = 0)
    (hbal : ∀ n < K, w n * b n = w (n + 1) * d (n + 1))
    (hD : ∀ n < K, D n = (∑ i ∈ range (n + 1), w i) / (w n * b n)) :
    (∀ n < K, 0 < D n) ∧ (∀ n < K, b n * D n = 1 + d n * D (n - 1)) := by
  have hprod (n : ℕ) (hn : n < K) :
      w n * b n * D n = ∑ i ∈ range (n + 1), w i := by
    rw [hD n hn, mul_div_cancel₀ _ (mul_pos (hw n hn.le) (hb n hn)).ne']
  constructor
  · intro n hn
    rw [hD n hn]
    apply div_pos _ (mul_pos (hw n hn.le) (hb n hn))
    apply sum_pos
    · intro i hi
      exact hw i (by have := mem_range.mp hi; omega)
    · exact ⟨n, mem_range.mpr (by omega)⟩
  · intro n hn
    apply mul_left_cancel₀ (hw n hn.le).ne'
    rw [← mul_assoc, hprod n hn, sum_range_succ]
    cases n with
    | zero => simp [hd]
    | succ m =>
      have h := hprod m (by omega)
      rw [hbal m (by omega)] at h
      rw [Nat.add_sub_cancel, ← h]
      ring

private theorem weightedCuts (K : ℕ) (b d D u : ℕ → ℝ) (hd : d 0 = 0) (hu : u K = 0)
    (heq : ∀ n < K, b n * D n = 1 + d n * D (n - 1)) :
    (∑ n ∈ range K, D n * (b n * u n - d (n + 1) * u (n + 1))) =
      ∑ n ∈ range K, u n := by
  let F (n : ℕ) := d n * D (n - 1) * u n
  calc
    _ = ∑ n ∈ range K, (u n + (F n - F (n + 1))) := by
      apply sum_congr rfl
      intro n hn
      dsimp [F]
      linarith only [congrArg (· * u n) (heq n (mem_range.mp hn))]
    _ = _ := by rw [sum_add_distrib, sum_range_sub']; simp [F, hd, hu]

/-- Section 9.1. For i < K take positive birth rates and positive balanced weights
with d(0) = 0. Form increments D as below and let S be their partial sums. Given
the upper cut inequalities for p ≤ 1 with u(K) = 0 and total pre-hit occupation
at most T, the crossing probability is at most min(1,(T+S_i)/S_K). -/
theorem enclosure_upper (K i : ℕ) (b d w D u : ℕ → ℝ) (T p : ℝ) (hi : i < K)
    (hb : ∀ n < K, 0 < b n) (hw : ∀ n ≤ K, 0 < w n) (hd : d 0 = 0)
    (hbal : ∀ n < K, w n * b n = w (n + 1) * d (n + 1))
    (hD : ∀ n < K, D n = (∑ j ∈ range (n + 1), w j) / (w n * b n))
    (hu : u K = 0) (ht : (∑ n ∈ range K, u n) ≤ T) (hp : p ≤ 1)
    (hcut : ∀ n < K, p ≤ (if n < i then 1 else 0) +
      (b n * u n - d (n + 1) * u (n + 1))) :
    p ≤ min 1 ((T + ∑ n ∈ range i, D n) / ∑ n ∈ range K, D n) := by
  obtain ⟨hpos, heq⟩ := weightIdentities K b d w D hb hw hd hbal hD
  have hM : 0 < ∑ n ∈ range K, D n :=
    sum_pos (fun n hn => hpos n (mem_range.mp hn)) ⟨i, mem_range.mpr hi⟩
  refine le_min hp ((le_div_iff₀ hM).mpr ?_)
  have hsum : (∑ n ∈ range K, D n * p) ≤
      ∑ n ∈ range K, (D n * (if n < i then 1 else 0) +
        D n * (b n * u n - d (n + 1) * u (n + 1))) := by
    apply sum_le_sum
    intro n hn
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hcut n (mem_range.mp hn)) (hpos n (mem_range.mp hn)).le
  have hf : (range K).filter (fun n => n < i) = range i := by
    ext n
    simp only [mem_filter, mem_range]
    omega
  rw [← sum_mul, sum_add_distrib, weightedCuts K b d D u hd hu heq] at hsum
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter, hf] at hsum
  linarith only [hsum, ht]

/-- Section 9.1. From level zero, use the same weights and increments with K > 0,
T,p ≥ 0 and u(K) = 0. Given exact cuts with residual r, occupation at least T(1−p)
and D-weighted residual at most B, p ≥ max(0,(T−B)/(S_K+T)). The stochastic
comparison providing B and its numerical evaluation are external. -/
theorem enclosure_lower (K : ℕ) (b d w D u r : ℕ → ℝ) (T p B : ℝ) (hK : 0 < K)
    (hb : ∀ n < K, 0 < b n) (hw : ∀ n ≤ K, 0 < w n) (hd : d 0 = 0)
    (hbal : ∀ n < K, w n * b n = w (n + 1) * d (n + 1))
    (hD : ∀ n < K, D n = (∑ j ∈ range (n + 1), w j) / (w n * b n))
    (hu : u K = 0) (hT : 0 ≤ T) (ht : T * (1 - p) ≤ ∑ n ∈ range K, u n)
    (hp : 0 ≤ p) (hcut : ∀ n < K, p + r n = b n * u n - d (n + 1) * u (n + 1))
    (hB : (∑ n ∈ range K, D n * r n) ≤ B) :
    max 0 ((T - B) / ((∑ n ∈ range K, D n) + T)) ≤ p := by
  obtain ⟨hpos, heq⟩ := weightIdentities K b d w D hb hw hd hbal hD
  have hM : 0 < ∑ n ∈ range K, D n :=
    sum_pos (fun n hn => hpos n (mem_range.mp hn)) ⟨0, mem_range.mpr hK⟩
  refine max_le hp ((div_le_iff₀ (add_pos_of_pos_of_nonneg hM hT)).mpr ?_)
  have hsum : (∑ n ∈ range K, D n * (p + r n)) = ∑ n ∈ range K, u n := by
    rw [← weightedCuts K b d D u hd hu heq]
    exact sum_congr rfl fun n hn => congrArg (D n * ·) (hcut n (mem_range.mp hn))
  simp only [mul_add, sum_add_distrib, ← sum_mul] at hsum
  linarith only [hsum, ht, hB]

end SharpTailsProofs

end
