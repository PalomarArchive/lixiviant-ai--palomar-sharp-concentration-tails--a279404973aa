module

public import SharpTails.Stationary

/-!
# Construction and uniqueness of the level law

Summability follows by comparison with the exponential series. The product
starts at one even when some upward rates vanish.
-/

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset Real

/-- **Stationary level flux, normalization.** If birth rates are nonnegative,
death rates at positive counts are positive and (n+1)b(n) ≤ A d(n+1) for
a finite A ≥ 0, the products of successive birth to death ratios are summable
with positive sum. Division by that sum gives the unique normalized
nonnegative law on all counts satisfying adjacent level balance. -/
theorem flux_normalized (b d : ℕ → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ n, 0 ≤ b n) (hd : ∀ n, 0 < d (n+1))
    (hu : ∀ n, b n * (n+1 : ℝ) ≤ A * d (n+1)) :
    let w := fun n : ℕ => ∏ j ∈ range n, b j / d (j+1)
    let Z := ∑' n, w n
    let law := fun π : ℕ → ℝ => (∀ n, 0 ≤ π n) ∧ HasSum π 1 ∧
      ∀ n, π n * b n = π (n+1) * d (n+1)
    Summable w ∧ 0 < Z ∧ law (fun n => w n / Z) ∧
      ∀ π, law π → π = (fun n => w n / Z) := by
  intro w Z law
  have hw : ∀ n, 0 ≤ w n :=
    fun n => prod_nonneg fun j _ => div_nonneg (hb j) (hd j).le
  have h0 : w 0 = 1 := by simp [w]
  have hs : ∀ n, w (n+1) = w n * b n / d (n+1) := by
    intro n
    simp only [w, prod_range_succ, mul_div_assoc]
  have hbound : ∀ n, w n * n.factorial ≤ A ^ n := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      have h : w (n+1) * (n+1 : ℝ) ≤ w n * A := by
        apply le_of_mul_le_mul_right _ (hd n)
        calc
          _ = w (n+1) * d (n+1) * (n+1 : ℝ) := by ring
          _ ≤ _ := by
            rw [hs, div_mul_cancel₀ _ (hd n).ne', mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_left (hu n) (hw n)
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, ← mul_assoc, pow_succ]
      calc
        _ ≤ w n * A * n.factorial := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
        _ = w n * n.factorial * A := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ih hA
  have hsum : Summable w := by
    apply Summable.of_nonneg_of_le hw _ (NormedSpace.expSeries_div_summable A)
    intro n
    exact (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos n : 0 < (n.factorial : ℝ))).mpr (hbound n)
  have hz : 0 < Z := by
    have hh := le_hasSum hsum.hasSum 0 (fun j _ => hw j)
    rw [h0] at hh
    exact lt_of_lt_of_le zero_lt_one hh
  refine ⟨hsum, hz, ⟨fun n => div_nonneg (hw n) hz.le, ?_, ?_⟩, ?_⟩
  · have h : HasSum (fun n => w n / Z) (Z / Z) := hsum.hasSum.div_const Z
    rwa [div_self hz.ne'] at h
  · intro n
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div (w (n+1)), hs, div_mul_cancel₀ _ (hd n).ne']
  intro π hπ
  obtain ⟨_, hn, hbal⟩ := hπ
  have hrec : ∀ n, π n = π 0 * w n := by
    intro n
    induction n with
    | zero => rw [h0, mul_one]
    | succ n ih =>
      rw [hs, ← mul_div_assoc, ← mul_assoc, ← ih, hbal n, mul_div_cancel_right₀ _ (hd n).ne']
  have heq : π 0 * Z = 1 := by
    have h : HasSum (fun n => π 0 * w n) 1 := by
      simpa only [show (fun n => π 0 * w n) = π from (funext hrec).symm] using hn
    exact (hsum.hasSum.mul_left (π 0)).unique h
  funext n
  rw [hrec, eq_div_iff hz.ne', mul_right_comm, heq, one_mul]

/-- Section 9.2. For V ≥ 1 and 0 ≤ δ ≤ 1/2 the adverse rates below give a unique
normalized nonnegative solution of adjacent balance. For any ζ > 0 and all sufficiently
large R, uniformly in V and δ, its tail at ⌈VR⌉ lies between exp(−(1+ζ) VR log R)
and exp(−(1−ζ) VR log R). This is a single observation of the level law. -/
theorem adverse_law (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ (V δ : ℝ), 1 ≤ V → 0 ≤ δ → δ ≤ 1 / 2 →
    let law := fun π : ℕ → ℝ => (∀ n, 0 ≤ π n) ∧ HasSum π 1 ∧
      ∀ n : ℕ, π n * ((1 + δ) * (2 * V + 4 * n) / 5) =
        π (n+1) * ((1 - δ) * (n+1 : ℝ) * (4 * V + 2 * n) / (5 * V))
    ∃ π, law π ∧ (∀ μ, law μ → μ = π) ∧ ∀ R ≥ X,
      exp (-(1+ζ) * (V * R * log R)) ≤ (∑' n : ℕ, if ⌈V * R⌉₊ ≤ n then π n else 0) ∧
      (∑' n : ℕ, if ⌈V * R⌉₊ ≤ n then π n else 0) ≤ exp (-(1-ζ) * (V * R * log R)) := by
  obtain ⟨X, hx, htail⟩ := adverse_stationary ζ hζ
  refine ⟨X, hx, ?_⟩
  intro V δ hV hδ hδ' law
  have hv : 0 < V := by linarith
  have hm : 0 < 1 - δ := by linarith
  let b : ℕ → ℝ := fun n => (1 + δ) * (2 * V + 4 * n) / 5
  let d : ℕ → ℝ := fun n => (1 - δ) * n * (4 * V + 2 * ((n : ℝ) - 1)) / (5 * V)
  have dd : ∀ n : ℕ, d (n+1) = (1 - δ) * (n+1 : ℝ) * (4 * V + 2 * n) / (5 * V) := by
    intro n
    simp [d]
  have hd : ∀ n, 0 < d (n+1) := by intro n; rw [dd]; positivity
  have hb : ∀ n, 0 ≤ b n := by intro n; dsimp [b]; positivity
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
  obtain ⟨_, _, ⟨hπ, h1, hbal⟩, huniq⟩ := flux_normalized b d (6 * V) (by positivity) hb hd hu
  refine ⟨_, ⟨hπ, h1, ?_⟩, ?_, ?_⟩
  · intro n
    rw [← dd n]
    exact hbal n
  · intro μ hμ
    refine huniq μ ⟨hμ.1, hμ.2.1, ?_⟩
    intro n
    rw [dd]
    exact hμ.2.2 n
  intro R hR
  refine htail V R δ hV hR hδ hδ' _ hπ h1 ?_
  intro n
  rw [← dd n]
  exact hbal n

end SharpTailsProofs
