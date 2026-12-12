module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Sharp stationary tails from level flux

Birth and death here mean changes of total by one. Only the rates at consecutive
levels enter the proof. The class of rate pairs includes immigration and death.
-/

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Real

private theorem series_mass (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (exp x) := by
  rw [exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private theorem upper_flux (π b d : ℕ → ℝ) (A : ℝ)
    (hπ : ∀ n, 0 ≤ π n) (hA : 0 ≤ A) (hd : ∀ n, 0 < d (n+1))
    (hbal : ∀ n, π n * b n = π (n+1) * d (n+1))
    (hu : ∀ n, b n * (n+1 : ℝ) ≤ A * d (n+1)) (n : ℕ) :
    π n * n.factorial ≤ π 0 * A ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : π (n+1) * (n+1 : ℝ) ≤ π n * A := by
      apply le_of_mul_le_mul_right _ (hd n)
      calc
        _ = π (n+1) * d (n+1) * (n+1 : ℝ) := by ring
        _ ≤ _ := by
          rw [← hbal n, mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hu n) (hπ n)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, ← mul_assoc, pow_succ]
    calc
      _ ≤ π n * A * n.factorial := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
      _ = π n * n.factorial * A := by ring
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ih hA

private theorem tail_summable (π : ℕ → ℝ) (hπ : ∀ n, 0 ≤ π n)
    (h1 : HasSum π 1) (N : ℕ) :
    Summable (fun n : ℕ => if N ≤ n then π n else 0) :=
  Summable.of_nonneg_of_le (by intro n; split; exact hπ _; exact le_rfl)
    (by intro n; split; exact le_rfl; exact hπ _) h1.summable

/-- **Stationary level flux, factorial and exponential bounds.** A normalized
nonnegative mass function π on all counts obeys adjacent level balance with
nonnegative birth rates b and positive downward rates d at positive counts.
If (n+1)b(n) ≤ a V d(n+1), then π(n) ≤ (aV)^n / n! and the mass at counts
at least N is ≤ exp(a V R)/R^N for every R ≥ 1. No process construction or
derivation of balance is assumed to be formalized. -/
theorem flux_upper (π b d : ℕ → ℝ) (a V : ℝ) (ha : 0 ≤ a) (hV : 0 < V)
    (hπ : ∀ n, 0 ≤ π n) (h1 : HasSum π 1)
    (_hb : ∀ n, 0 ≤ b n) (hd : ∀ n, 0 < d (n+1))
    (hbal : ∀ n, π n * b n = π (n+1) * d (n+1))
    (hu : ∀ n, b n * (n+1 : ℝ) ≤ a * V * d (n+1)) :
    (∀ n : ℕ, π n ≤ (a * V) ^ n / (n.factorial : ℝ)) ∧
    ∀ (N : ℕ) (R : ℝ), 1 ≤ R →
      (∑' n : ℕ, if N ≤ n then π n else 0) ≤ exp (a * V * R) / R ^ N := by
  have hp : π 0 ≤ 1 := le_hasSum h1 0 (fun i _ => hπ i)
  have hfac : ∀ n : ℕ, π n ≤ (a * V) ^ n / (n.factorial : ℝ) := by
    intro n
    apply (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos n : 0 < (n.factorial : ℝ))).mpr
    exact (upper_flux π b d (a * V) hπ (by positivity) hd hbal hu n).trans
      (mul_le_of_le_one_left (by positivity) hp)
  refine ⟨hfac, ?_⟩
  intro N R hR
  have hR0 : 0 < R := by linarith
  apply (le_div_iff₀ (pow_pos hR0 N)).mpr
  apply hasSum_le _ ((tail_summable π hπ h1 N).hasSum.mul_right (R ^ N)) (series_mass _)
  intro n
  split
  next h =>
    calc
      _ ≤ (a * V) ^ n / (n.factorial : ℝ) * R ^ n :=
        mul_le_mul (hfac n) (pow_le_pow_right₀ hR h) (by positivity) (by positivity)
      _ = _ := by rw [div_mul_eq_mul_div, ← mul_pow]
  · rw [zero_mul]
    positivity

/-- Section 9.2. For a ≥ 0, ζ > 0 and nonnegative births with positive deaths
above zero, assume (n+1)b(n)/d(n+1) ≤ aV. Any normalized nonnegative balanced law
has tail at ⌈VR⌉ at most exp(−(1−ζ) VR log R) for V ≥ 1 and R ≥ exp(a/ζ). -/
theorem flux_sharp_upper (a ζ : ℝ) (ha : 0 ≤ a) (hζ : 0 < ζ) :
    ∀ (V R : ℝ), 1 ≤ V → exp (a / ζ) ≤ R → ∀ (π b d : ℕ → ℝ),
    (∀ n, 0 ≤ π n) → HasSum π 1 → (∀ n, 0 ≤ b n) → (∀ n, 0 < d (n+1)) →
    (∀ n, π n * b n = π (n+1) * d (n+1)) →
    (∀ n, b n * (n+1 : ℝ) ≤ a * V * d (n+1)) →
    (∑' n : ℕ, if ⌈V * R⌉₊ ≤ n then π n else 0) ≤ exp (-(1-ζ) * (V * R * log R)) := by
  intro V R hV hR π b d hπ h1 hb hd hbal hu
  have hv : 0 < V := by linarith
  have hr : 1 ≤ R := (one_le_exp_iff.mpr (by positivity : 0 ≤ a / ζ)).trans hR
  have hrp : 0 < R := by linarith
  have hlog := (div_le_iff₀ hζ).mp ((le_log_iff_exp_le hrp).mpr hR)
  apply ((flux_upper π b d a V ha hv hπ h1 hb hd hbal hu).2 _ R hr).trans
  rw [div_le_iff₀ (by positivity), ← exp_log (pow_pos hrp ⌈V * R⌉₊),
    log_pow, ← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hlog (by positivity : 0 ≤ V * R),
    mul_le_mul_of_nonneg_right (Nat.le_ceil (V * R)) (log_nonneg hr)]

private theorem lower_flux (π b d : ℕ → ℝ) (A : ℝ)
    (hπ : ∀ n, 0 ≤ π n) (hA : 0 ≤ A) (hd : ∀ n, 0 < d (n+1))
    (hbal : ∀ n, π n * b n = π (n+1) * d (n+1))
    (hl : ∀ n, A * d (n+1) ≤ b n * (n+1 : ℝ)) (n : ℕ) :
    π 0 * A ^ n ≤ π n * n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : π n * A ≤ π (n+1) * (n+1 : ℝ) := by
      apply le_of_mul_le_mul_right _ (hd n)
      calc
        _ ≤ π (n+1) * d (n+1) * (n+1 : ℝ) := by
          rw [← hbal n, mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hl n) (hπ n)
        _ = _ := by ring
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, ← mul_assoc (π (n+1)), pow_succ,
      ← mul_assoc (π 0)]
    calc
      _ ≤ π n * n.factorial * A := mul_le_mul_of_nonneg_right ih hA
      _ = π n * A * n.factorial := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

private theorem flux_zero (π b d : ℕ → ℝ) (A : ℝ)
    (hπ : ∀ n, 0 ≤ π n) (h1 : HasSum π 1) (hA : 0 ≤ A) (hd : ∀ n, 0 < d (n+1))
    (hbal : ∀ n, π n * b n = π (n+1) * d (n+1))
    (hu : ∀ n, b n * (n+1 : ℝ) ≤ A * d (n+1)) : exp (-A) ≤ π 0 := by
  rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos A)]
  apply hasSum_le _ h1 ((series_mass A).mul_left (π 0))
  intro n
  rw [← mul_div_assoc, le_div_iff₀ (by exact_mod_cast Nat.factorial_pos n : 0 < (n.factorial : ℝ))]
  exact upper_flux π b d A hπ hA hd hbal hu n

private theorem flux_single (π b d : ℕ → ℝ) (a c V R : ℝ) (ha : 0 ≤ a) (hc : 0 < c)
    (hv : 0 < V) (hr : 0 < R) (hπ : ∀ n, 0 ≤ π n) (h1 : HasSum π 1)
    (hd : ∀ n, 0 < d (n+1)) (hbal : ∀ n, π n * b n = π (n+1) * d (n+1))
    (hl : ∀ n, c * V * d (n+1) ≤ b n * (n+1 : ℝ))
    (hu : ∀ n, b n * (n+1 : ℝ) ≤ a * V * d (n+1))
    (N : ℕ) (hN : (N : ℝ) ≤ 2 * (V * R)) :
    exp (-(a * V) - N * (log R + log (2 / c))) ≤ π N := by
  rw [exp_sub, exp_nat_mul, exp_add, exp_log hr, exp_log (by positivity : 0 < 2 / c),
    div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (pow_pos (show 0 < c * V by positivity) N)
  have hf : (N.factorial : ℝ) ≤ (2 * (V * R)) ^ N := by
    apply le_trans _ (pow_le_pow_left₀ (Nat.cast_nonneg _) hN N)
    exact_mod_cast Nat.factorial_le_pow N
  calc
    _ ≤ π 0 * (c * V)^N :=
      mul_le_mul_of_nonneg_right (flux_zero π b d _ hπ h1 (by positivity) hd hbal hu) (by positivity)
    _ ≤ π N * N.factorial := lower_flux π b d _ hπ (by positivity) hd hbal hl N
    _ ≤ π N * (2 * (V * R))^N := mul_le_mul_of_nonneg_left hf (hπ N)
    _ = _ := by
      rw [mul_assoc (π N), ← mul_pow]
      congr 2
      field_simp

/-- Section 9.2. For 0 < c ≤ a, ζ > 0 and positive deaths above zero, assume
cV ≤ (n+1)b(n)/d(n+1) ≤ aV. The mass at ⌈VR⌉ gives a tail lower bound of
exp(−(1+ζ) VR log R) for every normalized nonnegative balanced law at V ≥ 1,
with a common cutoff. This is a stationary tail at one time. -/
theorem flux_sharp_lower (a c ζ : ℝ) (hc : 0 < c) (hca : c ≤ a) (hζ : 0 < ζ) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ (V R : ℝ), 1 ≤ V → X ≤ R → ∀ (π b d : ℕ → ℝ),
    (∀ n, 0 ≤ π n) → HasSum π 1 → (∀ n, 0 < d (n+1)) →
    (∀ n, π n * b n = π (n+1) * d (n+1)) →
    (∀ n, c * V * d (n+1) ≤ b n * (n+1 : ℝ)) →
    (∀ n, b n * (n+1 : ℝ) ≤ a * V * d (n+1)) →
    exp (-(1+ζ) * (V * R * log R)) ≤ (∑' n : ℕ, if ⌈V * R⌉₊ ≤ n then π n else 0) := by
  have ha := hc.trans_le hca
  let C := a + 1 + 2 * |log (2 / c)|
  have hx : 1 ≤ exp (C / ζ) := one_le_exp_iff.mpr (by dsimp [C]; positivity)
  refine ⟨exp (C / ζ), hx, ?_⟩
  intro V R hV hR π b d hπ h1 hd hbal hl hu
  have hr := hx.trans hR
  have hv : 0 < V := by linarith
  have hrp : 0 < R := by linarith
  have hVR : 1 ≤ V * R := one_le_mul_of_one_le_of_one_le hV hr
  let N := ⌈V * R⌉₊
  have hn : (N : ℝ) ≤ V * R + 1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ V * R)).le
  have h2 : (N : ℝ) ≤ 2 * (V * R) := by linarith
  have hbound : π N ≤ (∑' n : ℕ, if N ≤ n then π n else 0) := by
    have h := le_hasSum (tail_summable π hπ h1 N).hasSum N (by
      intro n _
      split
      · exact hπ n
      · exact le_rfl)
    simpa only [le_refl, ite_true] using h
  apply le_trans _ hbound
  apply le_trans _ (flux_single π b d a c V R ha.le hc hv hrp hπ h1 hd hbal hl hu N h2)
  apply exp_le_exp.mpr
  have hlog := (div_le_iff₀ hζ).mp ((le_log_iff_exp_le hrp).mpr hR)
  have hcost := mul_le_mul_of_nonneg_right hlog (by positivity : 0 ≤ V * R)
  dsimp [C] at hcost
  have h1' := mul_le_mul_of_nonneg_right hn (log_nonneg hr)
  have h2' := mul_le_mul_of_nonneg_right h2 (abs_nonneg (log (2 / c)))
  have h3 := mul_le_mul_of_nonneg_left (le_abs_self (log (2 / c))) (Nat.cast_nonneg N)
  have h4 : V ≤ V * R := le_mul_of_one_le_right hv.le hr
  have h5 : R ≤ V * R := le_mul_of_one_le_left hrp.le hV
  linarith only [hcost, h1', h2', h3, mul_le_mul_of_nonneg_left h4 ha.le, h5,
    log_le_sub_one_of_pos hrp]

/-- **Section 9, stationary specialization.** For the adverse total chain, the birth
rate at n is (1+δ)(2V+4n)/5 and the death rate at n+1 is
(1−δ)(n+1)(4V+2n)/(5V). For every slack ζ > 0 a single threshold works for
0 ≤ δ ≤ 1/2 and V ≥ 1. Every normalized nonnegative law satisfying the displayed
balance has stationary tail trapped between the two Poisson-scale exponents.
This does not establish the reduction to the total chain or the one-day certificate. -/
theorem adverse_stationary (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ (V R δ : ℝ), 1 ≤ V → X ≤ R → 0 ≤ δ → δ ≤ 1 / 2 →
    ∀ π : ℕ → ℝ, (∀ n, 0 ≤ π n) → HasSum π 1 →
    (∀ n : ℕ, π n * ((1 + δ) * (2 * V + 4 * n) / 5) =
      π (n+1) * ((1 - δ) * (n+1 : ℝ) * (4 * V + 2 * n) / (5 * V))) →
    exp (-(1+ζ) * (V * R * log R)) ≤ (∑' n : ℕ, if ⌈V * R⌉₊ ≤ n then π n else 0) ∧
    (∑' n : ℕ, if ⌈V * R⌉₊ ≤ n then π n else 0) ≤ exp (-(1-ζ) * (V * R * log R)) := by
  obtain ⟨X, hx, lower⟩ := flux_sharp_lower 6 (1 / 2) ζ (by norm_num) (by norm_num) hζ
  refine ⟨max X (exp (6 / ζ)), hx.trans (le_max_left _ _), ?_⟩
  intro V R δ hV hR hδ hδ' π hπ h1 hbal
  obtain ⟨hr₁, hr₂⟩ := max_le_iff.mp hR
  have hv : 0 < V := by linarith
  have hm : 0 < 1 - δ := by linarith
  let b : ℕ → ℝ := fun n => (1 + δ) * (2 * V + 4 * n) / 5
  let d : ℕ → ℝ := fun n => (1 - δ) * n * (4 * V + 2 * ((n : ℝ) - 1)) / (5 * V)
  have dd : ∀ n : ℕ, d (n+1) = (1 - δ) * (n+1 : ℝ) * (4 * V + 2 * n) / (5 * V) := by
    intro n
    simp [d]
  have hd : ∀ n, 0 < d (n+1) := by intro n; rw [dd]; positivity
  have hb : ∀ n, 0 ≤ b n := by intro n; dsimp [b]; positivity
  have eq : ∀ n, π n * b n = π (n+1) * d (n+1) := by
    intro n
    rw [dd]
    exact hbal n
  have hl : ∀ n, 1 / 2 * V * d (n+1) ≤ b n * (n+1 : ℝ) := by
    intro n
    have h : (1 - δ) * (4 * V + 2 * n) ≤ 2 * ((1 + δ) * (2 * V + 4 * n)) := by
      nlinarith [mul_nonneg hδ hv.le, mul_nonneg hδ (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [dd]
    dsimp [b]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (n+1 : ℝ)), h]
  have hu : ∀ n, b n * (n+1 : ℝ) ≤ 6 * V * d (n+1) := by
    intro n
    have h : (1 + δ) * (2 * V + 4 * n) ≤ 6 * ((1 - δ) * (4 * V + 2 * n)) := by
      calc
        _ ≤ 3 * (1 - δ) * (2 * V + 4 * n) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ _ := by linarith only [mul_nonneg hm.le hv.le]
    rw [dd]
    dsimp [b]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (n+1 : ℝ)), h]
  exact ⟨lower V R hV hr₁ π b d hπ h1 hd eq hl hu,
    flux_sharp_upper 6 ζ (by norm_num) hζ V R hV hr₂ π b d hπ h1 hb hd eq hu⟩

end SharpTailsProofs
