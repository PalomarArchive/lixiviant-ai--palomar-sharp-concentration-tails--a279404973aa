module

public import SharpTails.Compensation
public import SharpTails.Network
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Crossing on stopped marked paths

The two mode tests are deterministic. The stochastic comparison involves only
ordinary expected jump counts and ordinary expected sojourn times on deterministic
intervals. Discounted weights and admissible averaged rows are constructed here.
-/

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset Real MeasureTheory

private theorem evalNat {Ω : Type} [MeasurableSpace Ω] (n : Ω → ℕ) (hn : Measurable n)
    (f : ℕ → Ω → ℝ) (hf : ∀ k, Measurable (f k)) : Measurable (fun ω => f (n ω) ω) := by
  have h : Measurable (fun p : Ω × ℕ => f p.2 p.1) :=
    measurable_from_prod_countable_left fun k => hf k
  exact h.comp (Measurable.prodMk measurable_id hn)

private theorem endHitMeas {Ω S : Type} [MeasurableSpace Ω]
    (F : Finset S) (n : Ω → ℕ) (X : Ω → ℕ → S) (hn : Measurable n)
    (hX : ∀ j x, MeasurableSet {ω | x = X ω j}) :
    MeasurableSet {ω | X ω (n ω) ∈ F} := by
  have heq : {ω | X ω (n ω) ∈ F} =
      ⋃ j : ℕ, {ω | n ω = j} ∩ ⋃ x ∈ F, {ω | x = X ω j} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨n ω, rfl, X ω (n ω), h, rfl⟩
    · rintro ⟨j, hj, x, hx, he⟩
      rwa [hj, ← he]
  rw [heq]
  exact MeasurableSet.iUnion fun j => (hn (measurableSet_singleton j)).inter
    (MeasurableSet.biUnion F.countable_toSet fun x _ => hX j x)

private theorem endIntegrable {Ω S : Type} [MeasurableSpace Ω] [DecidableEq S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : Ω → ℕ) (X : Ω → ℕ → S)
    (T : Ω → ℕ → ℝ) (x : S) (c : ℝ) (hc : 0 < c) (hn : Measurable n)
    (hX : ∀ j y, MeasurableSet {ω | y = X ω j}) (hT : ∀ j, Measurable fun ω => T ω j)
    (ht : ∀ ω, 0 ≤ T ω (n ω + 1)) :
    Integrable (fun ω => endClock c x (n ω) (X ω) (T ω)) μ := by
  have hm : Measurable (fun ω => endClock c x (n ω) (X ω) (T ω)) := by
    apply evalNat n hn (fun k ω => endClock c x k (X ω) (T ω))
    intro k
    exact Measurable.ite (hX k x)
      (Real.continuous_exp.measurable.comp (measurable_const.mul (hT (k + 1)))) measurable_const
  apply (integrable_const (μ := μ) (1 : ℝ)).mono' hm.aestronglyMeasurable
  apply ae_of_all
  intro ω
  unfold endClock
  split
  · rw [Real.norm_of_nonneg (exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (ht ω))
  · simp

private theorem holdIntegrable {Ω S : Type} [MeasurableSpace Ω] [DecidableEq S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : Ω → ℕ) (X : Ω → ℕ → S)
    (T : Ω → ℕ → ℝ) (x : S) (c : ℝ) (hc : 0 < c) (hn : Measurable n)
    (hX : ∀ j y, MeasurableSet {ω | y = X ω j}) (hT : ∀ j, Measurable fun ω => T ω j)
    (h0 : ∀ ω, T ω 0 = 0) (ht : ∀ ω, ∀ j ≤ n ω, T ω j ≤ T ω (j + 1)) :
    Integrable (fun ω => heldClock c x (n ω) (X ω) (T ω)) μ := by
  have hm : Measurable (fun ω => heldClock c x (n ω) (X ω) (T ω)) := by
    have hz (j : ℕ) : Measurable (fun ω => exp (-c * T ω j)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul (hT j))
    apply evalNat n hn (fun k ω => heldClock c x k (X ω) (T ω))
    intro k
    unfold heldClock
    apply Finset.measurable_sum
    intro j _
    exact Measurable.ite (hX j x) (((hz j).sub (hz (j+1))).div_const c) measurable_const
  apply (integrable_const (μ := μ) (1 / c)).mono' hm.aestronglyMeasurable
  apply ae_of_all
  intro ω
  let Z (j : ℕ) := exp (-c * T ω j)
  have hz (j : ℕ) (hj : j ∈ range (n ω + 1)) : 0 ≤ (Z j - Z (j + 1)) / c :=
    div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (ht ω j (Nat.le_of_lt_succ (mem_range.mp hj))) (neg_nonpos.mpr hc.le)))) hc.le
  have hu : 0 ≤ heldClock c x (n ω) (X ω) (T ω) := by
    apply sum_nonneg
    intro j hj
    split
    · exact hz j hj
    · exact le_rfl
  rw [Real.norm_of_nonneg hu]
  calc
    _ ≤ ∑ j ∈ range (n ω + 1), (Z j - Z (j + 1)) / c := by
      apply sum_le_sum
      intro j hj
      split
      · exact le_rfl
      · exact hz j hj
    _ ≤ 1 / c := by
      rw [← Finset.sum_div, sum_range_sub']
      apply div_le_div_of_nonneg_right _ hc.le
      have hzero : Z 0 = 1 := by simp [Z, h0]
      rw [hzero]
      exact sub_le_self _ (exp_pos _).le

private theorem markIntegrable {Ω S I : Type} [MeasurableSpace Ω] [DecidableEq S] [DecidableEq I]
    (μ : Measure Ω) (n : Ω → ℕ) (X : Ω → ℕ → S) (L : Ω → ℕ → I)
    (T : Ω → ℕ → ℝ) (x : S) (i : I) (c H : ℝ) (hc : 0 < c) (hn : Measurable n)
    (hX : ∀ j y, MeasurableSet {ω | y = X ω j}) (hL : ∀ j l, MeasurableSet {ω | l = L ω j})
    (hT : ∀ j, Measurable fun ω => T ω j)
    (ht : ∀ ω, ∀ j < n ω, 0 < T ω (j + 1) ∧ T ω (j + 1) ≤ H)
    (hi : Integrable (fun ω => markedBetween x i (n ω) (X ω) (L ω) (T ω) 0 H) μ) :
    Integrable (fun ω => markedClock c x i (n ω) (X ω) (L ω) (T ω)) μ := by
  have hm : Measurable (fun ω => markedClock c x i (n ω) (X ω) (L ω) (T ω)) := by
    apply evalNat n hn (fun k ω => markedClock c x i k (X ω) (L ω) (T ω))
    intro k
    unfold markedClock
    apply Finset.measurable_sum
    intro j _
    exact Measurable.ite (hX j x) (Measurable.ite (hL j i)
      (Real.continuous_exp.measurable.comp (measurable_const.mul (hT (j+1)))) measurable_const)
      measurable_const
  apply hi.mono' hm.aestronglyMeasurable
  apply ae_of_all
  intro ω
  have hu : 0 ≤ markedClock c x i (n ω) (X ω) (L ω) (T ω) := by
    apply sum_nonneg
    intro j _
    split_ifs <;> positivity
  rw [Real.norm_of_nonneg hu]
  unfold markedClock markedBetween
  apply sum_le_sum
  intro j hj
  obtain ⟨ha, hb⟩ := ht ω j (mem_range.mp hj)
  by_cases hx : x = X ω j
  · by_cases hl : i = L ω j
    · simp only [hx, hl, ha, hb, and_self, ↓reduceIte]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) ha.le)
    · simp [hl]
  · simp [hx]

/-- **Theorem 2.1, stopped-path implication.** Consider measurable finite marked
paths started at s, stopped on reaching count VR or at H. State X j holds from
T j to T (j+1), with mark L j at the right endpoint for j < n. Interior states
are in A, exits in F with overshoot capped at K. On each deterministic interval
(a,b], assume integrable counts and holding times, with expected counts for each
source and label between the corresponding rates times expected holding time.
Given the two mode tests, the simulation test valid throughout that rate box,
and the specified cost and radius bounds, the actual probability of reaching
VR by H has the sharp upper bound. No discounted balance law, finite jump
budget uniform over samples, or Markov policy is assumed. The existence of
the paths and tests, and the ordinary interval comparison, remain inputs. -/
theorem process_crossing {Ω I : Type} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    {d K : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : Ω → ℕ) (X : Ω → ℕ → (Fin d → ℕ)) (L : Ω → ℕ → I) (T : Ω → ℕ → ℝ)
    (s : Fin d → ℕ) (A F : Finset (Fin d → ℕ))
    (dest : (Fin d → ℕ) → I → (Fin d → ℕ)) (lo hi : (Fin d → ℕ) → I → ℝ)
    (D E : (Fin d → ℕ) → ℝ) (V R H θ ζ c r G B C₀ M : ℝ)
    (hV : 1 ≤ V) (hR : 1 ≤ R) (hH : 0 ≤ H)
    (hz : 0 < ζ) (hz' : ζ < 1) (hθ : 1 - ζ / 4 ≤ θ) (hu : θ ≤ 1)
    (hc : 0 < c) (hr : 0 < r) (hg : 0 < G)
    (hn : Measurable n) (hX : ∀ j x, MeasurableSet {ω | x = X ω j})
    (hL : ∀ j i, MeasurableSet {ω | i = L ω j}) (hT : ∀ j, Measurable fun ω => T ω j)
    (hinit : ∀ ω, X ω 0 = s ∧ T ω 0 = 0)
    (hjump : ∀ ω, ∀ j < n ω, X ω j ∈ A ∧ X ω (j+1) = dest (X ω j) (L ω j) ∧
      T ω j < T ω (j+1))
    (ht : ∀ ω, ∀ j ≤ n ω, 0 ≤ T ω j ∧ T ω j ≤ T ω (j+1) ∧ T ω (j+1) ≤ H)
    (hstop : ∀ ω, (X ω (n ω) ∈ A ∧ T ω (n ω + 1) = H) ∨
      (X ω (n ω) ∈ F ∧ T ω (n ω + 1) = T ω (n ω)))
    (hbox : ∀ x i, 0 ≤ lo x i ∧ lo x i ≤ hi x i)
    (hcomp : ∀ x ∈ A, ∀ i, ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      let U := fun ω => heldBetween x (n ω) (X ω) (T ω) a b
      let J := fun ω => markedBetween x i (n ω) (X ω) (L ω) (T ω) a b
      Integrable U μ ∧ Integrable J μ ∧
      lo x i * (∫ ω, U ω ∂μ) ≤ (∫ ω, J ω ∂μ) ∧ (∫ ω, J ω ∂μ) ≤ hi x i * (∫ ω, U ω ∂μ))
    (hd : ∀ x, 0 < D x) (he : ∀ x, 0 < E x)
    (sim : ∀ rate : (Fin d → ℕ) → I → ℝ, (∀ x i, lo x i ≤ rate x i ∧ rate x i ≤ hi x i) →
      ∀ x, x ∈ A ∨ x ∈ F → drift rate dest D x + c * (E x - D x) ≤ 0)
    (res : ResetGenerator D E K (R*V) r (exp (θ * log R)))
    (cap : ∀ x ∈ F, (∑ i, hi x i) + c ≤ c * G)
    (bound : r + K + d*(R*V) ≤ B) (birth : B/(R*V) ≤ R)
    (cost : exp (c*H) * (B/r) * exp B * G ≤ (1+H) * exp (M * V * R))
    (hs : countStock s ≤ K) (start : (countStock s : ℝ) ≤ C₀ * V)
    (inside : ∀ x ∈ A, (countStock x : ℝ) < V * R)
    (out : ∀ x ∈ F, V * R ≤ countStock x ∧ countStock x ≤ K)
    (radius : 8 * C₀ ≤ ζ * R) (scale : 2 * M ≤ ζ * log R) :
    μ.real {ω | ∃ j ≤ n ω, V * R ≤ countStock (X ω j)} ≤
      min 1 ((1+H) * exp (-(1-ζ) * (V * R * log R))) := by
  have hAF : Disjoint A F := Finset.disjoint_left.mpr fun x hx hy =>
    not_le.mpr (inside x hx) (out x hy).1
  have hit : {ω | ∃ j ≤ n ω, V * R ≤ countStock (X ω j)} = {ω | X ω (n ω) ∈ F} := by
    ext ω
    constructor
    · rintro ⟨j, hj, h⟩
      rcases hj.eq_or_lt with h' | h'
      · subst j
        rcases hstop ω with hterm | hterm
        · exact (not_le.mpr (inside _ hterm.1) h).elim
        · exact hterm.1
      · exact (not_le.mpr (inside _ (hjump ω j h').1) h).elim
    · exact fun h => ⟨n ω, le_rfl, (out _ h).1⟩
  have htime (ω : Ω) (j : ℕ) (h : j ≤ n ω) := (ht ω j h).2.1
  have hmark (ω : Ω) (j : ℕ) (h : j < n ω) : 0 < T ω (j+1) ∧ T ω (j+1) ≤ H :=
    ⟨lt_of_le_of_lt (ht ω j h.le).1 (hjump ω j h).2.2, (ht ω j h.le).2.2⟩
  have hheld (x : Fin d → ℕ) (_ : x ∈ A) :=
    holdIntegrable μ n X T x c hc hn hX hT (fun ω => (hinit ω).2) htime
  have hmarked (x : Fin d → ℕ) (hx : x ∈ A) (i : I) :=
    markIntegrable μ n X L T x i c H hc hn hX hL hT hmark (hcomp x hx i 0 H le_rfl hH).2.1
  have hfinal (x : Fin d → ℕ) (_ : x ∈ F) :=
    endIntegrable μ n X T x c hc hn hX hT
      (fun ω => (ht ω _ le_rfl).1.trans (htime ω _ le_rfl))
  obtain ⟨rate, hb, occ, raw⟩ := discounted_paths μ n X L T A F s dest lo hi c H hc hAF
    (fun x i => (hbox x i).2) hinit (fun ω j h => ⟨(hjump ω j h).1, (hjump ω j h).2.1⟩)
    htime (fun ω => ⟨(ht ω _ le_rfl).2.2, hstop ω⟩) (endHitMeas F n X hn hX)
    hheld hfinal hmarked (fun x hx i =>
      ordinary_compensation μ n X L T x i c H _ _ hc (hbox x i).1
        ((hbox x i).1.trans (hbox x i).2) ht (fun ω j h => (hmark ω j h).1)
        (hheld x hx) (hmarked x hx i) (hcomp x hx i))
  rw [hit]
  exact sharp_crossing hV hR hH hz hz' hθ hu hc hr hg occ raw measureReal_le_one hd he
    (sim rate hb) res (fun x _ i => (hbox x i).1.trans (hb x i).1)
    (fun x hx => (add_le_add_left (sum_le_sum fun i _ => (hb x i).2) c).trans (cap x hx))
    bound birth cost hs start (Nat.le_ceil (V*R))
    (fun x hx => ⟨Nat.ceil_le.mpr (out x hx).1, (out x hx).2⟩) radius scale

end SharpTailsProofs

end
