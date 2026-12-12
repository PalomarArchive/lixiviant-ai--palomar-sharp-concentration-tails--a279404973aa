module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.SplitIfs

/-!
# Closing the recurrence at late observation times

The probabilistic part supplies the lookback recurrence and the compensator estimate.
The argument below chooses cutoffs uniform in volume and in the observation time.
-/

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Real

private theorem absorbPoly (C w ε : ℝ) (k : ℕ) (hC : 0 < C) (hε : 0 < ε) :
    ∃ X : ℝ, ∀ V r : ℝ, 1 ≤ V → 2 ≤ r → X ≤ r →
      log (C * (V * r) ^ k) + w * (V * r) ≤ ε * (V * r * log r) := by
  refine ⟨exp ((C + k + w) / ε), ?_⟩
  intro V r hV hr hX
  have h : 1 ≤ V * r := by nlinarith
  have hp : 0 < V * r := by linarith
  have hrp : 0 < r := by linarith
  have hlog := (div_le_iff₀ hε).mp ((le_log_iff_exp_le hrp).mpr hX)
  rw [log_mul hC.ne' (pow_pos hp k).ne', log_pow]
  have hc : log C ≤ C * (V * r) := by
    linarith [log_le_sub_one_of_pos hC, mul_le_mul_of_nonneg_left h hC.le]
  have hk : (k : ℝ) * log (V * r) ≤ k * (V * r) := by
    exact mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos hp]) (by positivity)
  linarith only [hc, hk, mul_le_mul_of_nonneg_right hlog hp.le]

private theorem scaleExp {x s t : ℝ} (hx : 0 < x) (h : log x + s ≤ t) :
    x * exp s ≤ exp t := by
  simpa only [exp_add, exp_log hx] using exp_le_exp.mpr h

/-- **Section 4, backward induction.** For any exponent 0 < a < b, a single threshold
works at all volumes V ≥ 1 and observation times t ≥ 0. Assume the one-time tail p obeys
the lookback recurrence from r₀ onward with source exp(−b Vr log r), lookback at least r
and multiplier bounded by C(Vr)^k (the recurrence uses this upper envelope). Then p
is bounded by exp(−a Vr log r). Deriving the recurrence from recovery is conventional. -/
theorem late_point (a b C r₀ : ℝ) (k : ℕ) (ha : 0 < a) (hab : a < b) (hC : 0 < C) :
    ∃ X : ℝ, 2 ≤ X ∧ ∀ (V t : ℝ) (p look : ℝ → ℝ), 1 ≤ V → 0 ≤ t →
      (∀ r ≥ r₀, r ≤ look r) →
      (∀ r ≥ r₀, p r ≤ exp (-b * (V * r * log r)) +
        (if look r < t then C * (V * r) ^ k * p (3 * r / 2) else 0)) →
      ∀ r ≥ X, p r ≤ exp (-a * (V * r * log r)) := by
  obtain ⟨Y, hY⟩ := absorbPoly 2 0 (b - a) 0 (by norm_num) (by linarith)
  obtain ⟨Z, hZ⟩ := absorbPoly (2 * C) 0 (a / 2) k (by positivity) (by positivity)
  let X := max (max 2 r₀) (max Y Z)
  have hX : 2 ≤ X := le_trans (le_max_left _ r₀) (le_max_left _ _)
  refine ⟨X, hX, ?_⟩
  intro V t p look hV _ht hlook hrec
  have hv : 0 < V := by linarith
  have step : ∀ n : ℕ, ∀ r ≥ X, t ≤ r + n →
      p r ≤ exp (-a * (V * r * log r)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro r hr ht
      have hr2 := hX.trans hr
      have hrp : 0 < r := by linarith
      obtain ⟨h₁, h₂⟩ := max_le_iff.mp hr
      have hr0 := (max_le_iff.mp h₁).2
      have hbase := hY V r hV hr2 (max_le_iff.mp h₂).1
      rw [pow_zero, mul_one, zero_mul, add_zero] at hbase
      have first : 2 * exp (-b * (V * r * log r)) ≤ exp (-a * (V * r * log r)) :=
        scaleExp (by norm_num) (by linarith only [hbase])
      apply (hrec r hr0).trans
      split_ifs with hlate
      ·   have hpos : 0 < n := by
            by_contra! h
            have hn : (n : ℝ) ≤ 0 := by exact_mod_cast h
            linarith [hlook r hr0]
          have hnext := ih (n - 1) (by omega) (3 * r / 2) (by linarith) (by
            rw [Nat.cast_sub hpos, Nat.cast_one]
            linarith)
          have hg : (3 / 2) * (V * r * log r) ≤ V * (3 * r / 2) * log (3 * r / 2) := by
            have hl := log_le_log hrp (show r ≤ 3 * r / 2 by linarith)
            linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ V * (3 * r / 2) by positivity)]
          have hcoef := hZ V r hV hr2 (max_le_iff.mp h₂).2
          rw [zero_mul, add_zero] at hcoef
          have second : 2 * C * (V * r)^k * p (3 * r / 2) ≤ exp (-a * (V * r * log r)) := by
            apply (mul_le_mul_of_nonneg_left hnext (by positivity : 0 ≤ 2 * C * (V * r)^k)).trans
            exact scaleExp (by positivity) (by
              linarith only [hcoef, mul_le_mul_of_nonneg_left hg ha.le])
          linarith only [first, second]
      · linarith only [first, exp_pos (-a * (V * r * log r))]
  intro r hr
  obtain ⟨n, hn⟩ := exists_nat_gt (t - r)
  exact step n r hr (by linarith)

private theorem shiftLoss {V R q : ℝ} (hV : 0 < V) (hq : 0 ≤ q) (hr : 0 < R - q / V) :
    V * R * log R - V * (R - q / V) * log (R - q / V) ≤ q * (1 + log R) := by
  have hR : 0 < R := by linarith [div_nonneg hq hV.le]
  have hs := log_le_sub_one_of_pos (div_pos hR hr)
  rw [log_div hR.ne' hr.ne'] at hs
  have ht := mul_le_mul_of_nonneg_right hs hr.le
  rw [sub_mul (R / (R - q / V)) 1, div_mul_cancel₀ _ hr.ne'] at ht
  have hx : V * (q / V) = q := mul_div_cancel₀ _ hV.ne'
  linarith only [mul_le_mul_of_nonneg_left ht hV.le, hx, congrArg (· * log R) hx]

/-- **Section 4, late-window transfer.** Fix 0 < a < b, jump bound q ≥ 0 and a
polynomial envelope C(Vr)^k. Assume the lookback recurrence for the one-time tail p
at the end time t + H and the compensator upper bound on window probability W, with
shift q/V. A single threshold independent of V ≥ 1, start t ≥ 0 and duration H ≥ 0
then gives W ≤ (1 + H) exp(−a VR log R). This proves the analytic transfer, taking
the two probability estimates as inputs. -/
theorem late_window (a b C r₀ q : ℝ) (k : ℕ) (ha : 0 < a) (hab : a < b) (hC : 0 < C)
    (hq : 0 ≤ q) :
    ∃ X : ℝ, 2 ≤ X ∧ ∀ (V t H : ℝ) (p look : ℝ → ℝ), 1 ≤ V → 0 ≤ t → 0 ≤ H →
      (∀ r ≥ r₀, r ≤ look r) →
      (∀ r ≥ r₀, p r ≤ exp (-b * (V * r * log r)) +
        (if look r < t + H then C * (V * r) ^ k * p (3 * r / 2) else 0)) →
      ∀ R ≥ X, ∀ W : ℝ, W ≤ p R + H * (C * (V * R)^k) * p (R - q / V) →
        W ≤ (1 + H) * exp (-a * (V * R * log R)) := by
  let d := (a + b) / 2
  have had : a < d := by dsimp [d]; linarith
  have hd : 0 < d := ha.trans had
  obtain ⟨Y, hY, point⟩ := late_point d b C r₀ k hd (by dsimp [d]; linarith) hC
  obtain ⟨Z, hz⟩ := absorbPoly C (d * q) (d - a) k hC (by linarith)
  refine ⟨max (Y + q) Z, le_trans (by linarith) (le_max_left _ _), ?_⟩
  intro V t H p look hV ht hH hlook hrec R hR W hW
  have hv : 0 < V := by linarith
  obtain ⟨hyR, hzR⟩ := max_le_iff.mp hR
  have hr2 : 2 ≤ R := by linarith
  have hr : 0 < R := by linarith
  have hs : Y ≤ R - q / V := by
    have hqv : q / V ≤ q := (div_le_iff₀ hv).mpr (by nlinarith)
    linarith
  have hp := point V (t + H) p look hV (by linarith) hlook hrec
  have h1 : p R ≤ exp (-a * (V * R * log R)) := by
    apply (hp R (by linarith)).trans
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg had.le)
      (mul_nonneg (by positivity) (log_nonneg (by linarith)))
  have h2 : C * (V * R)^k * p (R - q / V) ≤ exp (-a * (V * R * log R)) := by
    apply (mul_le_mul_of_nonneg_left (hp _ hs) (by positivity : 0 ≤ C * (V * R)^k)).trans
    apply scaleExp (by positivity)
    have hshift := shiftLoss hv hq (show 0 < R - q / V by linarith)
    have hh : 1 + log R ≤ V * R := by nlinarith [log_le_sub_one_of_pos hr]
    have hbound := mul_le_mul_of_nonneg_left (hshift.trans (mul_le_mul_of_nonneg_left hh hq)) hd.le
    linarith only [hbound, hz V R hV hr2 hzR]
  apply hW.trans
  rw [mul_assoc H, add_mul, one_mul]
  exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 hH)


private theorem halvingBound (L : ℝ) (u : ℕ → ℝ) (h0 : u 0 ≤ 1)
    (hstep : ∀ n < ⌈3 * L / log 2⌉₊, u (n + 1) ≤ u n / 2) :
    u ⌈3 * L / log 2⌉₊ ≤ exp (-3 * L) := by
  have htwo : 0 < (2 : ℝ) := by norm_num
  have h : ∀ n ≤ ⌈3 * L / log 2⌉₊, u n ≤ exp (-(n : ℝ) * log 2) := by
    intro n hn
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have hn' : n < ⌈3 * L / log 2⌉₊ := hn
      apply (hstep n hn').trans
      rw [Nat.cast_succ, neg_add, add_mul, exp_add, neg_one_mul, exp_neg, exp_log htwo,
        ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (ih hn'.le) htwo.le
  apply (h _ le_rfl).trans
  apply exp_le_exp.mpr
  have hc := (div_le_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))).mp
    (Nat.le_ceil (3 * L / log 2))
  linarith only [hc]

/-- Section 4. For 0 < a < b ≤ 3 assume a polynomial envelope, lookback ≥ r,
a visit bound with exponent b, halving of the missed mass through the stated block
count, and the recursive comparison at 3r/2. The supplied window estimate then gives
W ≤ (1+H) exp(−a VR log R) uniformly for V ≥ 1, t,H ≥ 0 and sufficiently large R.
The probability comparisons and lookback are inputs. -/
theorem late_from_blocks (a b C r₀ q : ℝ) (k : ℕ) (ha : 0 < a) (hab : a < b)
    (hb : b ≤ 3) (hC : 0 < C) (hq : 0 ≤ q) :
    ∃ X : ℝ, 2 ≤ X ∧ ∀ (V t H : ℝ) (p look : ℝ → ℝ) (miss : ℝ → ℕ → ℝ),
      1 ≤ V → 0 ≤ t → 0 ≤ H →
      (∀ r ≥ r₀, r ≤ look r ∧ 2 + look r ≤ C * (V * r)^k) →
      (∀ r ≥ r₀, miss r 0 ≤ 1 ∧ ∀ n < ⌈3 * (V * r * log r) / log 2⌉₊,
        miss r (n + 1) ≤ miss r n / 2) →
      (∀ r ≥ r₀, p r ≤ (1 + look r) * exp (-b * (V * r * log r)) +
        miss r ⌈3 * (V * r * log r) / log 2⌉₊ +
        (if look r < t + H then C * (V * r)^k * p (3 * r / 2) else 0)) →
      ∀ R ≥ X, ∀ W : ℝ, W ≤ p R + H * (C * (V * R)^k) * p (R - q / V) →
        W ≤ (1 + H) * exp (-a * (V * R * log R)) := by
  let d := (a + b) / 2
  have had : a < d := by dsimp [d]; linarith
  have hdb : 0 < b - d := by dsimp [d]; linarith
  obtain ⟨Y, hY⟩ := absorbPoly C 0 (b - d) k hC hdb
  let r₁ := max r₀ (max 2 Y)
  obtain ⟨X, hX, close⟩ := late_window a d C r₁ q k ha had hC hq
  refine ⟨X, hX, ?_⟩
  intro V t H p look miss hV ht hH hlook hmiss hcompare
  apply close V t H p look hV ht hH (fun r hr => (hlook r ((max_le_iff.mp hr).1)).1)
  intro r hr
  obtain ⟨hr0, hrest⟩ := max_le_iff.mp hr
  obtain ⟨hr2, hrY⟩ := max_le_iff.mp hrest
  have hv : 0 < V := by linarith
  have hrp : 0 < r := by linarith
  have hL : 0 ≤ V * r * log r := mul_nonneg (by positivity) (log_nonneg (by linarith))
  have htail : miss r ⌈3 * (V * r * log r) / log 2⌉₊ ≤ exp (-b * (V * r * log r)) := by
    apply (halvingBound _ _ (hmiss r hr0).1 (hmiss r hr0).2).trans
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hb) hL)
  have hcost : C * (V * r)^k * exp (-b * (V * r * log r)) ≤ exp (-d * (V * r * log r)) := by
    apply scaleExp (by positivity)
    have hy := hY V r hV hr2 hrY
    rw [zero_mul, add_zero] at hy
    linarith only [hy]
  apply (hcompare r hr0).trans
  apply add_le_add_left
  have hc := mul_le_mul_of_nonneg_right (hlook r hr0).2 (exp_pos (-b * (V * r * log r))).le
  linarith only [hc, htail, hcost]

end SharpTailsProofs

end
