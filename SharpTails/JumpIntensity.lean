module

public import SharpTails.Compensation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Stopped interval compensators

Use the time integral of the actual rate while the process occupies the
specified source stock. Paths are already stopped at the threshold or horizon.
-/

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset Real MeasureTheory

/-- Integrated rate for one source and one label in the observation interval
(a,b]. Each holding interval is clipped at both endpoints. -/
def jumpExposure {S : Type} [DecidableEq S] (x : S) (n : ℕ) (X : ℕ → S)
    (T : ℕ → ℝ) (rate : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∑ j ∈ range (n+1), if x = X j then
    ∫ t in max a (min b (T j))..max a (min b (T (j+1))), rate t else 0

private theorem jumpExposure_bounds {S : Type} [DecidableEq S] (x : S) (n : ℕ)
    (X : ℕ → S) (T : ℕ → ℝ) (rate : ℝ → ℝ) (a b lo hi : ℝ)
    (ht : ∀ j ≤ n, T j ≤ T (j+1)) (ha : 0 ≤ a)
    (hint : ∀ u v : ℝ, 0 ≤ u → u ≤ v → IntervalIntegrable rate volume u v)
    (hbox : ∀ t ≥ 0, lo ≤ rate t ∧ rate t ≤ hi) :
    lo * heldBetween x n X T a b ≤ jumpExposure x n X T rate a b ∧
      jumpExposure x n X T rate a b ≤ hi * heldBetween x n X T a b := by
  let z (j : ℕ) := max a (min b (T j))
  have hs (j : ℕ) (hj : j ∈ range (n+1)) :
      lo * (z (j+1) - z j) ≤ (∫ t in z j..z (j+1), rate t) ∧
      (∫ t in z j..z (j+1), rate t) ≤ hi * (z (j+1) - z j) := by
    have hz : 0 ≤ z j := ha.trans (le_max_left _ _)
    have hle : z j ≤ z (j+1) :=
      max_le_max le_rfl (min_le_min le_rfl (ht j (Nat.le_of_lt_succ (mem_range.mp hj))))
    have h := hint _ _ hz hle
    have h₁ := intervalIntegral.integral_mono_on hle (intervalIntegrable_const (c := lo)) h
      (fun t h' => (hbox t (hz.trans h'.1)).1)
    have h₂ := intervalIntegral.integral_mono_on hle h (intervalIntegrable_const (c := hi))
      (fun t h' => (hbox t (hz.trans h'.1)).2)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h₁ h₂
    exact ⟨(mul_comm _ _).le.trans h₁, h₂.trans (mul_comm _ _).le⟩
  unfold heldBetween jumpExposure
  rw [Finset.mul_sum, Finset.mul_sum]
  constructor
  · apply sum_le_sum
    intro j hj
    split
    · exact (hs j hj).1
    · simp
  · apply sum_le_sum
    intro j hj
    split
    · exact (hs j hj).2
    · simp

private theorem heldOrdinary {Ω S : Type} [MeasurableSpace Ω] [DecidableEq S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : Ω → ℕ) (X : Ω → ℕ → S)
    (T : Ω → ℕ → ℝ) (x : S) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hn : Measurable n)
    (hX : ∀ j y, MeasurableSet {ω | y = X ω j}) (hT : ∀ j, Measurable fun ω => T ω j)
    (ht : ∀ ω, ∀ j ≤ n ω, T ω j ≤ T ω (j + 1)) :
    Integrable (fun ω => heldBetween x (n ω) (X ω) (T ω) a b) μ := by
  have hm : Measurable (fun p : Ω × ℕ => heldBetween x p.2 (X p.1) (T p.1) a b) := by
    apply measurable_from_prod_countable_left
    intro k
    have hz (j : ℕ) : Measurable (fun ω => max a (min b (T ω j))) :=
      measurable_const.max (measurable_const.min (hT j))
    dsimp only [heldBetween]
    apply Finset.measurable_sum
    intro j _
    exact Measurable.ite (hX j x) ((hz (j+1)).sub (hz j)) measurable_const
  apply (integrable_const (μ := μ) b).mono' (hm.comp (Measurable.prodMk measurable_id hn)).aestronglyMeasurable
  apply ae_of_all
  intro ω
  let Z (j : ℕ) := max a (min b (T ω j))
  have hz (j : ℕ) (hj : j ∈ range (n ω + 1)) : 0 ≤ Z (j + 1) - Z j :=
    sub_nonneg.mpr (max_le_max le_rfl
      (min_le_min le_rfl (ht ω j (Nat.le_of_lt_succ (mem_range.mp hj)))))
  have hu : 0 ≤ heldBetween x (n ω) (X ω) (T ω) a b := by
    apply sum_nonneg
    intro j hj
    split
    · exact hz j hj
    · exact le_rfl
  change ‖heldBetween x (n ω) (X ω) (T ω) a b‖ ≤ b
  rw [Real.norm_of_nonneg hu]
  calc
    _ ≤ ∑ j ∈ range (n ω + 1), (Z (j + 1) - Z j) := by
      apply sum_le_sum
      intro j hj
      split
      · exact le_rfl
      · exact hz j hj
    _ ≤ b := by
      rw [sum_range_sub]
      exact (sub_le_self _ (ha.trans (le_max_left _ _))).trans (max_le hab (min_le_left _ _))

/-- The expected number of jumps of a given label from x equals its expected
integrated intensity on every deterministic interval. The average-rate
inequalities then follow for any path-dependent intensity in the box. -/
theorem interval_of_compensator {Ω S I : Type} [MeasurableSpace Ω]
    [DecidableEq S] [DecidableEq I] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : Ω → ℕ) (X : Ω → ℕ → S) (L : Ω → ℕ → I) (T : Ω → ℕ → ℝ)
    (x : S) (i : I) (rate : Ω → ℝ → ℝ) (lo hi : ℝ)
    (hn : Measurable n) (hX : ∀ j y, MeasurableSet {ω | y = X ω j})
    (hT : ∀ j, Measurable fun ω => T ω j)
    (ht : ∀ ω, ∀ j ≤ n ω, T ω j ≤ T ω (j + 1))
    (hint : ∀ ω u v, 0 ≤ u → u ≤ v → IntervalIntegrable (rate ω) volume u v)
    (hbox : ∀ ω t, 0 ≤ t → lo ≤ rate ω t ∧ rate ω t ≤ hi)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hcomp :
      let Z := fun ω => jumpExposure x (n ω) (X ω) (T ω) (rate ω) a b
      let J := fun ω => markedBetween x i (n ω) (X ω) (L ω) (T ω) a b
      Integrable Z μ ∧ Integrable J μ ∧ (∫ ω, J ω ∂μ) = ∫ ω, Z ω ∂μ) :
    let U := fun ω => heldBetween x (n ω) (X ω) (T ω) a b
    let J := fun ω => markedBetween x i (n ω) (X ω) (L ω) (T ω) a b
    Integrable U μ ∧ Integrable J μ ∧
      lo * (∫ ω, U ω ∂μ) ≤ (∫ ω, J ω ∂μ) ∧ (∫ ω, J ω ∂μ) ≤ hi * (∫ ω, U ω ∂μ) := by
  intro U J
  have hu := heldOrdinary μ n X T x a b ha hab hn hX hT ht
  obtain ⟨hz, hj, he⟩ := hcomp
  refine ⟨hu, hj, ?_⟩
  have hs (ω : Ω) := jumpExposure_bounds x (n ω) (X ω) (T ω) (rate ω)
    a b lo hi (ht ω) ha (hint ω) (hbox ω)
  unfold J
  rw [he, ← integral_const_mul, ← integral_const_mul]
  exact ⟨integral_mono (hu.const_mul lo) hz (fun ω => (hs ω).1),
    integral_mono hz (hu.const_mul hi) (fun ω => (hs ω).2)⟩

end SharpTailsProofs

end
