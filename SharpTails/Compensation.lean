module

public import SharpTails.Discount

/-!
# From ordinary expected counts to discounted expected counts

A uniform partition sandwiches each discounted count or holding integral
between two weighted sums of the ordinary quantities. The same weights are
used for both on each interval. Shrinking the mesh removes the loss.
-/

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset MeasureTheory Real Filter Topology

/-- Holding time at x in the deterministic interval (a,b], for a ≤ b.
Clip both endpoints of every sojourn to the interval before subtracting. -/
def heldBetween {S : Type} [DecidableEq S] (x : S) (n : ℕ) (X : ℕ → S)
    (T : ℕ → ℝ) (a b : ℝ) : ℝ :=
  ∑ j ∈ range (n + 1), if x = X j then
    max a (min b (T (j + 1))) - max a (min b (T j)) else 0

/-- Count of jumps carrying label i out of x in the interval (a,b]. -/
def markedBetween {S I : Type} [DecidableEq S] [DecidableEq I] (x : S) (i : I)
    (n : ℕ) (X : ℕ → S) (L : ℕ → I) (T : ℕ → ℝ) (a b : ℝ) : ℝ :=
  ∑ j ∈ range n, if x = X j ∧ i = L j ∧ a < T (j + 1) ∧ T (j + 1) ≤ b
    then (1 : ℝ) else 0

private theorem expSandwich {a b u v c : ℝ} (hc : 0 < c)
    (ha : a ≤ u) (hu : u ≤ v) (hv : v ≤ b) :
    exp (-c * b) * (v - u) ≤ (exp (-c * u) - exp (-c * v)) / c ∧
    (exp (-c * u) - exp (-c * v)) / c ≤ exp (-c * a) * (v - u) := by
  have hdiff (x y : ℝ) : (-c * x - -c * y + 1) * exp (-c * y) ≤ exp (-c * x) := by
    apply (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (exp_pos _).le).trans
    rw [← exp_add, sub_add_cancel]
  constructor
  · have h := exp_le_exp.mpr (mul_le_mul_of_nonpos_left hv (neg_nonpos.mpr hc.le))
    apply (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hu)).trans
    exact (le_div_iff₀ hc).mpr (by linarith only [hdiff u v])
  · have h := exp_le_exp.mpr (mul_le_mul_of_nonpos_left ha (neg_nonpos.mpr hc.le))
    apply le_trans _ (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hu))
    exact (div_le_iff₀ hc).mpr (by linarith only [hdiff v u])

private theorem sigBounds {α : Type} (F : Finset α) (p q w : α → ℝ) (l r : ℝ)
    (h : ∀ j ∈ F, l * w j ≤ p j - q j ∧ p j - q j ≤ r * w j) :
    l * (∑ j ∈ F, w j) ≤ (∑ j ∈ F, p j) - (∑ j ∈ F, q j) ∧
    (∑ j ∈ F, p j) - (∑ j ∈ F, q j) ≤ r * (∑ j ∈ F, w j) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact ⟨sum_le_sum fun j hj => (h j hj).1, sum_le_sum fun j hj => (h j hj).2⟩

private theorem holdSlice {S : Type} [DecidableEq S] (x : S) (n : ℕ) (X : ℕ → S)
    (T : ℕ → ℝ) (a b c : ℝ) (hc : 0 < c) (hab : a ≤ b) (ht : ∀ j ≤ n, T j ≤ T (j+1)) :
    let d := fun t => heldClock c x n X (fun j => min t (T j))
    exp (-c * b) * heldBetween x n X T a b ≤ d b - d a ∧
    d b - d a ≤ exp (-c * a) * heldBetween x n X T a b := by
  have clip (t : ℝ) : exp (-c * max a (min b t)) =
      exp (-c * min b t) - exp (-c * min a t) + exp (-c * a) := by
    rcases le_total t a with h | h
    · rw [min_eq_right (h.trans hab), min_eq_right h, max_eq_left h, sub_self, zero_add]
    · rw [min_eq_left h, max_eq_right (le_min hab h), sub_add_cancel]
  dsimp only [heldClock, heldBetween]
  apply sigBounds
  intro j hj
  by_cases hx : x = X j
  · simp only [hx, ↓reduceIte]
    have h := expSandwich hc (le_max_left a (min b (T j)))
      (max_le_max le_rfl (min_le_min le_rfl (ht j (Nat.le_of_lt_succ (mem_range.mp hj)))))
      (max_le hab (min_le_left b _))
    rw [clip, clip] at h
    rw [← sub_div]
    convert h using 2 <;> ring
  · simp [hx]

private def beforeMark {S I : Type} [DecidableEq S] [DecidableEq I] (x : S) (i : I)
    (n : ℕ) (X : ℕ → S) (L : ℕ → I) (T : ℕ → ℝ) (c b : ℝ) : ℝ :=
  ∑ j ∈ range n, if x = X j then
    (if i = L j then (if T (j + 1) ≤ b then exp (-c * T (j + 1)) else 0) else 0) else 0

private theorem markSlice {S I : Type} [DecidableEq S] [DecidableEq I] (x : S) (i : I)
    (n : ℕ) (X : ℕ → S) (L : ℕ → I) (T : ℕ → ℝ) (a b c : ℝ)
    (hc : 0 < c) (hab : a ≤ b) :
    let d := beforeMark x i n X L T c
    exp (-c * b) * markedBetween x i n X L T a b ≤ d b - d a ∧
    d b - d a ≤ exp (-c * a) * markedBetween x i n X L T a b := by
  dsimp only [beforeMark, markedBetween]
  apply sigBounds
  intro j _
  by_cases hx : x = X j
  · by_cases hi : i = L j
    · by_cases ha : T (j+1) ≤ a
      · simp [hx, hi, ha, ha.trans hab, not_lt.mpr ha]
      · by_cases hb : T (j+1) ≤ b
        · simp only [hx, hi, hb, ha, not_le.mp ha, ↓reduceIte, and_self, sub_zero, mul_one]
          exact ⟨exp_le_exp.mpr (mul_le_mul_of_nonpos_left hb (neg_nonpos.mpr hc.le)),
            exp_le_exp.mpr (mul_le_mul_of_nonpos_left (not_le.mp ha).le (neg_nonpos.mpr hc.le))⟩
        · simp [hx, hi, ha, hb]
    · simp [hi]
  · simp [hx]

private def meshSum {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ℝ → ℝ → Ω → ℝ) (c δ : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ range N, exp (-c * ((k + 1 : ℝ) * δ)) *
    ∫ ω, A (k * δ) ((k + 1 : ℝ) * δ) ω ∂μ

private theorem meshBounds {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ℝ → ℝ → Ω → ℝ) (d : Ω → ℝ → ℝ) (U : Ω → ℝ) (c H δ : ℝ) (N : ℕ)
    (hδ : 0 < δ) (hN : H ≤ N * δ)
    (hA : ∀ a b, 0 ≤ a → a ≤ b → Integrable (A a b) μ) (hU : Integrable U μ)
    (hzero : ∀ ω, d ω 0 = 0) (hend : ∀ ω, ∀ t ≥ H, d ω t = U ω)
    (hs : ∀ ω a b, a ≤ b → exp (-c * b) * A a b ω ≤ d ω b - d ω a ∧
      d ω b - d ω a ≤ exp (-c * a) * A a b ω) :
    meshSum μ A c δ N ≤ (∫ ω, U ω ∂μ) ∧
      (∫ ω, U ω ∂μ) ≤ exp (c * δ) * meshSum μ A c δ N := by
  let B (k : ℕ) (ω : Ω) := exp (-c * ((k + 1 : ℝ) * δ)) * A (k * δ) ((k + 1 : ℝ) * δ) ω
  have hle (k : ℕ) : (k : ℝ) * δ ≤ (k + 1 : ℝ) * δ := by linarith
  have hi (k : ℕ) (_ : k ∈ range N) : Integrable (B k) μ :=
    (hA _ _ (by positivity) (hle k)).const_mul _
  have hmesh : meshSum μ A c δ N = ∫ ω, ∑ k ∈ range N, B k ω ∂μ := by
    rw [integral_finsetSum _ hi]
    simp only [B, meshSum, integral_const_mul]
  have htel (ω : Ω) :
      (∑ k ∈ range N, (d ω ((k + 1 : ℝ) * δ) - d ω (k * δ))) = U ω := by
    have h := sum_range_sub (fun k : ℕ => d ω (k * δ)) N
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, hzero, hend ω _ hN,
      sub_zero] using h
  rw [hmesh, ← integral_const_mul]
  constructor
  · apply integral_mono (integrable_finsetSum _ hi) hU
    intro ω
    rw [← htel ω]
    exact sum_le_sum fun k _ => (hs ω _ _ (hle k)).1
  · apply integral_mono hU ((integrable_finsetSum _ hi).const_mul _)
    intro ω
    dsimp only
    rw [← htel ω, Finset.mul_sum]
    apply sum_le_sum
    intro k _
    unfold B
    rw [← mul_assoc, ← exp_add, show c * δ + -c * ((k + 1 : ℝ) * δ) =
      -c * (k * δ) by ring]
    exact (hs ω _ _ (hle k)).2

private theorem removeLoss {c x y : ℝ} (h : ∀ δ : ℝ, 0 < δ → x ≤ exp (c * δ) * y) :
    x ≤ y := by
  have hcont : Continuous (fun δ : ℝ => exp (c * δ) * y) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const
  have hlim : Tendsto (fun δ : ℝ => exp (c * δ) * y) (𝓝[>] 0) (𝓝 y) := by
    simpa only [mul_zero, exp_zero, one_mul] using
      (hcont.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono h)

private theorem meshTransfer {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B : ℝ → ℝ → Ω → ℝ) (c H p q x y : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hx : ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, H ≤ N * δ →
      meshSum μ A c δ N ≤ x ∧ x ≤ exp (c * δ) * meshSum μ A c δ N)
    (hy : ∀ δ : ℝ, 0 < δ → ∀ N : ℕ, H ≤ N * δ →
      meshSum μ B c δ N ≤ y ∧ y ≤ exp (c * δ) * meshSum μ B c δ N)
    (h : ∀ a b, 0 ≤ a → a ≤ b → p * (∫ ω, A a b ω ∂μ) ≤ q * (∫ ω, B a b ω ∂μ)) :
    p * x ≤ q * y := by
  apply removeLoss (c := c)
  intro δ hδ
  obtain ⟨N, hN'⟩ := exists_nat_gt (H / δ)
  have hN := ((div_lt_iff₀ hδ).mp hN').le
  have hsum : p * meshSum μ A c δ N ≤ q * meshSum μ B c δ N := by
    unfold meshSum
    rw [Finset.mul_sum, Finset.mul_sum]
    apply sum_le_sum
    intro k _
    rw [mul_left_comm p, mul_left_comm q]
    exact mul_le_mul_of_nonneg_left (h _ _ (by positivity) (by linarith)) (exp_pos _).le
  apply (mul_le_mul_of_nonneg_left (hx δ hδ N hN).2 hp).trans
  rw [mul_left_comm p]
  exact mul_le_mul_of_nonneg_left
    (hsum.trans (mul_le_mul_of_nonneg_left (hy δ hδ N hN).1 hq)) (exp_pos _).le

/-- **Section 3, deterministic intervals suffice.** Fix a state x and label i.
On every deterministic (a,b] with 0 ≤ a ≤ b, suppose the expected marked count
is between lo and hi times the expected time spent at x. For finite trajectories
up to H with positive jump times, the same inequalities hold after discounting
counts and holding time by exp(−ct). Ordinary interval quantities and discounted
totals are assumed integrable. This supplies the rate comparison in discounted_paths. -/
theorem ordinary_compensation {Ω S I : Type} [MeasurableSpace Ω] [DecidableEq S]
    [DecidableEq I] (μ : Measure Ω) (n : Ω → ℕ) (X : Ω → ℕ → S) (L : Ω → ℕ → I)
    (T : Ω → ℕ → ℝ) (x : S) (i : I) (c H lo hi : ℝ)
    (hc : 0 < c) (hl : 0 ≤ lo) (hh : 0 ≤ hi)
    (ht : ∀ ω, ∀ j ≤ n ω, 0 ≤ T ω j ∧ T ω j ≤ T ω (j + 1) ∧ T ω (j + 1) ≤ H)
    (hj : ∀ ω, ∀ j < n ω, 0 < T ω (j + 1))
    (hu : Integrable (fun ω => heldClock c x (n ω) (X ω) (T ω)) μ)
    (hm : Integrable (fun ω => markedClock c x i (n ω) (X ω) (L ω) (T ω)) μ)
    (hcomp : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      let U := fun ω => heldBetween x (n ω) (X ω) (T ω) a b
      let J := fun ω => markedBetween x i (n ω) (X ω) (L ω) (T ω) a b
      Integrable U μ ∧ Integrable J μ ∧
      lo * (∫ ω, U ω ∂μ) ≤ (∫ ω, J ω ∂μ) ∧ (∫ ω, J ω ∂μ) ≤ hi * (∫ ω, U ω ∂μ)) :
    let u := ∫ ω, heldClock c x (n ω) (X ω) (T ω) ∂μ
    let j := ∫ ω, markedClock c x i (n ω) (X ω) (L ω) (T ω) ∂μ
    lo * u ≤ j ∧ j ≤ hi * u := by
  let A (a b : ℝ) (ω : Ω) := heldBetween x (n ω) (X ω) (T ω) a b
  let B (a b : ℝ) (ω : Ω) := markedBetween x i (n ω) (X ω) (L ω) (T ω) a b
  let U (ω : Ω) := heldClock c x (n ω) (X ω) (T ω)
  let J (ω : Ω) := markedClock c x i (n ω) (X ω) (L ω) (T ω)
  have hA (δ : ℝ) (hδ : 0 < δ) (N : ℕ) (hN : H ≤ N * δ) :
      meshSum μ A c δ N ≤ (∫ ω, U ω ∂μ) ∧
        (∫ ω, U ω ∂μ) ≤ exp (c * δ) * meshSum μ A c δ N := by
    apply meshBounds μ A (fun ω a => heldClock c x (n ω) (X ω) (fun j => min a (T ω j)))
      U c H δ N hδ hN (fun a b ha hab => (hcomp a b ha hab).1) hu
    · intro ω
      apply sum_eq_zero
      intro j h
      obtain ⟨h₀, h₁, _⟩ := ht ω j (Nat.le_of_lt_succ (mem_range.mp h))
      simp [min_eq_left h₀, min_eq_left (h₀.trans h₁)]
    · intro ω t ht'
      unfold U heldClock
      apply sum_congr rfl
      intro j h
      obtain ⟨_, h₁, h₂⟩ := ht ω j (Nat.le_of_lt_succ (mem_range.mp h))
      simp only [min_eq_right (h₁.trans (h₂.trans ht')), min_eq_right (h₂.trans ht')]
    · intro ω a b hab
      exact holdSlice x (n ω) (X ω) (T ω) a b c hc hab (fun j h => (ht ω j h).2.1)
  have hB (δ : ℝ) (hδ : 0 < δ) (N : ℕ) (hN : H ≤ N * δ) :
      meshSum μ B c δ N ≤ (∫ ω, J ω ∂μ) ∧
        (∫ ω, J ω ∂μ) ≤ exp (c * δ) * meshSum μ B c δ N := by
    apply meshBounds μ B (fun ω => beforeMark x i (n ω) (X ω) (L ω) (T ω) c)
      J c H δ N hδ hN (fun a b ha hab => (hcomp a b ha hab).2.1) hm
    · intro ω
      apply sum_eq_zero
      intro j h
      simp [not_le.mpr (hj ω j (mem_range.mp h))]
    · intro ω t ht'
      unfold J beforeMark markedClock
      apply sum_congr rfl
      intro j h
      simp [(ht ω j (mem_range.mp h).le).2.2.trans ht']
    · intro ω a b hab
      exact markSlice x i (n ω) (X ω) (L ω) (T ω) a b c hc hab
  constructor
  · have h := meshTransfer μ A B c H lo 1 _ _ hl zero_le_one hA hB
      (fun a b ha hab => by rw [one_mul]; exact (hcomp a b ha hab).2.2.1)
    rw [one_mul] at h
    exact h
  · have h := meshTransfer μ B A c H 1 hi _ _ zero_le_one hh hB hA
      (fun a b ha hab => by rw [one_mul]; exact (hcomp a b ha hab).2.2.2)
    rw [one_mul] at h
    exact h

end SharpTailsProofs

end
