module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Finset.Max

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset Real

/-- Local inequalities for the reset test E up to count K. The factor t is the
counter tilt, B bounds the total reset rate in death-rate units and b bounds the
inverse probability of any prescribed birth before tilting. Down and up may use
different predecessors. Every stock of mass zero must equal z. -/
def ResetRows {S : Type} (mass : S → ℕ) (z : S) (E : S → ℝ)
    (K : ℕ) (t B b : ℝ) : Prop :=
  (∀ x, mass x = 0 → x = z) ∧
  (∀ x, 0 < mass x → mass x ≤ K →
    ∃ y, mass x = mass y + 1 ∧ t * ((mass x : ℝ) * E y) ≤ B * E x) ∧
  (∀ x, 0 < mass x → mass x ≤ K →
    ∃ y, mass x = mass y + 1 ∧ E x ≤ (b * t) * E y)

/-- Aggregate the active deaths in a reset row. At positive population, at least one
legal deletion has continuation value at most C divided by t times the total count.
The row may also spend weight on other nonnegative transitions. -/
theorem choose_death {d : ℕ} (n : Fin d → ℕ) (F : Fin d → ℝ) (t C : ℝ)
    (hn : 0 < ∑ i, n i) (ht : 0 < t)
    (row : t * (∑ i, (n i : ℝ) * F i) ≤ C) :
    ∃ i, 0 < n i ∧ t * (↑(∑ j, n j) * F i) ≤ C := by
  have hex : ∃ i, 0 < n i := by
    by_contra! h
    simp [show n = 0 from funext fun i => Nat.eq_zero_of_le_zero (h i)] at hn
  obtain ⟨i, hi⟩ := hex
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image
    (univ.filter fun k => 0 < n k) F ⟨i, by simp [hi]⟩
  refine ⟨j, (mem_filter.mp hj).2, le_trans (mul_le_mul_of_nonneg_left ?_ ht.le) row⟩
  rw [Nat.cast_sum, Finset.sum_mul]
  refine sum_le_sum fun k hk => ?_
  by_cases h : 0 < n k
  · exact mul_le_mul_of_nonneg_left (hmin k (mem_filter.mpr ⟨hk,h⟩)) (by positivity)
  · simp [Nat.eq_zero_of_not_pos h]

private theorem down {S : Type} {mass : S → ℕ} {z : S} {E : S → ℝ}
    {K : ℕ} {t B b : ℝ} (r : ResetRows mass z E K t B b)
    (ht : 0 < t) (hB : 0 < B) (x : S) (hx : mass x ≤ K) :
    t ^ mass x * E z * (mass x).factorial ≤ B ^ mass x * E x := by
  induction x using (measure mass).wf.induction with
  | h x ih =>
    by_cases h0 : mass x = 0
    · rw [h0, r.1 x h0]
      simp
    obtain ⟨y, h, hy⟩ := r.2.1 x (by omega) hx
    have aux := ih y (show mass y < mass x by omega) (by omega)
    rw [h, pow_succ, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    rw [h] at hy
    calc
      _ = t * (↑(mass y + 1) * (t ^ mass y * E z * (mass y).factorial)) := by ring
      _ ≤ t * (↑(mass y + 1) * (B ^ mass y * E y)) := by gcongr
      _ = B ^ mass y * (t * (↑(mass y + 1) * E y)) := by ring
      _ ≤ B ^ mass y * (B * E x) := by gcongr
      _ = _ := by ring

private theorem up {S : Type} {mass : S → ℕ} {z : S} {E : S → ℝ}
    {K : ℕ} {t B b : ℝ} (r : ResetRows mass z E K t B b)
    (ht : 0 < t) (hb : 0 < b) (x : S) (hx : mass x ≤ K) :
    E x ≤ (b*t) ^ mass x * E z := by
  induction x using (measure mass).wf.induction with
  | h x ih =>
    by_cases h0 : mass x = 0
    · rw [h0, r.1 x h0]
      simp
    obtain ⟨y, h, hy⟩ := r.2.2 x (by omega) hx
    have aux := ih y (show mass y < mass x by omega) (by omega)
    rw [h, pow_succ', mul_assoc]
    exact hy.trans (mul_le_mul_of_nonneg_left aux (by positivity))

/-- Section 3.1. Reset comparison for arbitrary stocks s and x at or below the cap.
Combining deaths to zero and prescribed births costs at most exp B times b to
the starting count, apart from the net counter tilt. No class-size factor occurs. -/
theorem reset_comparison {S : Type} {mass : S → ℕ} {z : S} {E : S → ℝ}
    {K : ℕ} {t B b : ℝ} (r : ResetRows mass z E K t B b)
    (ht : 0 < t) (hB : 0 < B) (hb : 0 < b) (he : ∀ y, 0 < E y)
    (s x : S) (hs : mass s ≤ K) (hx : mass x ≤ K) :
    t ^ mass x * E s ≤ (b*t) ^ mass s * exp B * E x := by
  have h := down r ht hB x hx
  have hv := (div_le_iff₀ (by positivity : 0 < ((mass x).factorial : ℝ))).mp
    (Real.pow_div_factorial_le_exp B hB.le (mass x))
  have hh : t ^ mass x * E z ≤ exp B * E x := by
    apply le_of_mul_le_mul_right _ (show 0 < ((mass x).factorial : ℝ) by positivity)
    exact h.trans (by rw [mul_right_comm (exp B)]; exact mul_le_mul_of_nonneg_right hv (he x).le)
  calc
    _ ≤ t ^ mass x * ((b*t) ^ mass s * E z) :=
      mul_le_mul_of_nonneg_left (up r ht hb s hs) (by positivity)
    _ = (b*t) ^ mass s * (t ^ mass x * E z) := by ring
    _ ≤ (b*t) ^ mass s * (exp B * E x) := by gcongr
    _ = _ := by ring

end SharpTailsProofs
