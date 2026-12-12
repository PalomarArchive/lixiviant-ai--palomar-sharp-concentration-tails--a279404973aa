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

/-- Section 9.2, unit steps from s ≤ N, stopped at N+1. For p ≥ 0 assume net cut
flows U(n) − D(n+1) ≥ p for s ≤ n ≤ N, U(s) ≤ W and n U(n) ≤ A D(n) for s < n ≤ N.
With A > 0, s ≤ A, nonnegative U on the cuts and D(N+1) ≥ 0, p R^N ≤ W exp(AR)
for any R > 0. In the application U and D count expected upward and downward departures. -/
theorem flux_crossing {s N : ℕ} {p A W R : ℝ} {U D : ℕ → ℝ}
    (hs : s ≤ N) (ha : 0 < A) (hsa : (s : ℝ) ≤ A)
    (hr : 0 < R) (hp : 0 ≤ p) (start : U s ≤ W)
    (pos : ∀ n, s ≤ n → n ≤ N → 0 ≤ U n)
    (endpt : 0 ≤ D (N+1))
    (cut : ∀ n, s ≤ n → n ≤ N → p ≤ U n - D (n+1))
    (ratio : ∀ n, s < n → n ≤ N → n * U n ≤ A * D n) :
    p * R^N ≤ W * exp (A*R) := by
  have hW : 0 ≤ W := (pos s le_rfl hs).trans start
  have fact : ∀ k : ℕ, k ≤ s → (k.factorial : ℝ) ≤ A^k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
      exact mul_le_mul ((Nat.cast_le.mpr hk).trans hsa) (ih (by omega))
        (by positivity) ha.le
  have flow : ∀ n, s ≤ n → n ≤ N → U n * n.factorial ≤ W * A^n := by
    intro n hsn
    induction n, hsn using Nat.le_induction with
    | base =>
      intro _
      exact mul_le_mul start (fact s le_rfl) (by positivity) hW
    | succ n hn ih =>
      intro h
      have hn' : n ≤ N := by omega
      have hd : D (n+1) ≤ U n := by linarith [cut n hn hn']
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      calc
        _ = (↑(n+1) * U (n+1)) * n.factorial := by ring
        _ ≤ (A * U n) * n.factorial :=
          mul_le_mul_of_nonneg_right ((ratio (n+1) (by omega) h).trans
            (mul_le_mul_of_nonneg_left hd ha.le)) (by positivity)
        _ = A * (U n * n.factorial) := by ring
        _ ≤ A * (W * A^n) := mul_le_mul_of_nonneg_left (ih hn') ha.le
        _ = _ := by ring
  have H := (div_le_iff₀ (by positivity : 0 < (N.factorial : ℝ))).mp
    (Real.pow_div_factorial_le_exp (A*R) (by positivity) N)
  have hend : p ≤ U N := by linarith [cut N hs le_rfl]
  apply le_of_mul_le_mul_right _ (show 0 < (N.factorial : ℝ) by positivity)
  calc
    _ = p * N.factorial * R^N := by ring
    _ ≤ W * A^N * R^N := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hend (by positivity : 0 ≤ (N.factorial : ℝ))).trans
        (flow N hs le_rfl)) (by positivity)
    _ = W * (A*R)^N := by rw [mul_pow, mul_assoc]
    _ ≤ W * (exp (A*R) * N.factorial) := mul_le_mul_of_nonneg_left H hW
    _ = _ := by ring

end SharpTailsProofs

