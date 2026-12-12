module

public import SharpTails.Crossing
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Discounted stopped occupation from path data

Finite paths have a sample-dependent number n of marked jumps. The state after
the j-th jump is X j, with X 0 the start, and the final clock time T (n+1)
is the earlier of the horizon and the exit. Integrate the change in discount
over each holding interval and telescope across the actual marked jumps.
-/

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset Real MeasureTheory

/-- Discounted holding time at x on a path with n jumps. On the j-th sojourn
the discount integral is (exp(−c Tⱼ) − exp(−c Tⱼ₊₁))/c, for c > 0.
The final interval ends at T (n+1), with zero length on exit. -/
def heldClock {S : Type} [DecidableEq S] (c : ℝ) (x : S) (n : ℕ)
    (X : ℕ → S) (T : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (n + 1), if x = X j then
    (exp (-c * T j) - exp (-c * T (j + 1))) / c else 0

/-- Discounted number of i-marked jumps from x. The label L j marks
the jump at time T (j+1) from X j to X (j+1). -/
def markedClock {S I : Type} [DecidableEq S] [DecidableEq I] (c : ℝ)
    (x : S) (i : I) (n : ℕ) (X : ℕ → S) (L : ℕ → I) (T : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range n, if x = X j then
    (if i = L j then exp (-c * T (j + 1)) else 0) else 0

/-- Discounted terminal mass assigned to x. -/
def endClock {S : Type} [DecidableEq S] (c : ℝ) (x : S) (n : ℕ)
    (X : ℕ → S) (T : ℕ → ℝ) : ℝ :=
  if x = X n then exp (-c * T (n + 1)) else 0

private theorem gatherJumps {S I : Type} [DecidableEq S] [DecidableEq I] [Fintype I]
    (c : ℝ) (n : ℕ) (X : ℕ → S) (L : ℕ → I) (T : ℕ → ℝ)
    (A : Finset S) (dest : S → I → S) (f : S → ℝ)
    (hj : ∀ j < n, X j ∈ A ∧ X (j + 1) = dest (X j) (L j)) :
    (∑ x ∈ A, ∑ i, markedClock c x i n X L T * (f (dest x i) - f x)) =
      ∑ j ∈ range n, exp (-c * T (j + 1)) * (f (X (j + 1)) - f (X j)) := by
  simp_rw [markedClock, Finset.sum_mul]
  conv_lhs =>
    arg 2
    ext x
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j h
  obtain ⟨hjA, hjX⟩ := hj j (mem_range.mp h)
  rw [Finset.sum_eq_single_of_mem (X j) hjA]
  · rw [Finset.sum_eq_single_of_mem (L j) (mem_univ _)]
    · simp [hjX]
    · intro i _ hi
      simp [hi]
  · intro x _ hx
    simp [hx]

private theorem gatherHolds {S : Type} [DecidableEq S]
    (c : ℝ) (n : ℕ) (X : ℕ → S) (T : ℕ → ℝ) (A : Finset S) (f : S → ℝ)
    (hc : 0 < c) (hj : ∀ j < n, X j ∈ A) (hend : X n ∉ A → T (n + 1) = T n) :
    (∑ x ∈ A, heldClock c x n X T * (c * f x)) =
      ∑ j ∈ range (n + 1), (exp (-c * T j) - exp (-c * T (j + 1))) * f (X j) := by
  simp_rw [heldClock, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j h
  by_cases hx : X j ∈ A
  · rw [Finset.sum_eq_single_of_mem (X j) hx]
    · simp only [↓reduceIte]
      rw [← mul_assoc, div_mul_cancel₀ _ hc.ne']
    · intro x _ hne
      simp [hne]
  · have heq : j = n := by
      have := mem_range.mp h
      have hn : ¬ j < n := fun hjn => hx (hj j hjn)
      omega
    subst j
    simp [hend hx]

private theorem pathBalance {S I : Type} [DecidableEq S] [DecidableEq I] [Fintype I]
    (c : ℝ) (n : ℕ) (X : ℕ → S) (L : ℕ → I) (T : ℕ → ℝ)
    (A F : Finset S) (dest : S → I → S) (f : S → ℝ)
    (hc : 0 < c) (ht : T 0 = 0) (hf : ∀ x, 0 ≤ f x)
    (hj : ∀ j < n, X j ∈ A ∧ X (j + 1) = dest (X j) (L j))
    (hend : X n ∉ A → T (n + 1) = T n) :
    (∑ x ∈ F, endClock c x n X T * f x) ≤ f (X 0) +
      ∑ x ∈ A, ((∑ i, markedClock c x i n X L T * (f (dest x i) - f x)) -
        heldClock c x n X T * (c * f x)) := by
  rw [Finset.sum_sub_distrib, gatherJumps c n X L T A dest f hj,
    gatherHolds c n X T A f hc (fun j h => (hj j h).1) hend, sum_range_succ]
  have tel : (∑ j ∈ range n, exp (-c * T (j + 1)) * (f (X (j + 1)) - f (X j))) -
      (∑ j ∈ range n, (exp (-c * T j) - exp (-c * T (j + 1))) * f (X j)) =
      exp (-c * T n) * f (X n) - f (X 0) := by
    rw [← Finset.sum_sub_distrib]
    let g (j : ℕ) := exp (-c * T j) * f (X j)
    calc
      _ = ∑ j ∈ range n, (g (j + 1) - g j) := by
        apply Finset.sum_congr rfl
        intro j _
        unfold g
        ring
      _ = _ := by rw [sum_range_sub]; simp [g, ht]
  have bound : (∑ x ∈ F, endClock c x n X T * f x) ≤ exp (-c * T (n + 1)) * f (X n) := by
    by_cases hx : X n ∈ F
    · rw [Finset.sum_eq_single_of_mem (X n) hx]
      · simp [endClock]
      · intro x _ hne
        simp [endClock, hne]
    · have hzero : ∀ x ∈ F, endClock c x n X T * f x = 0 := by
        intro x hx'
        have hne : x ≠ X n := fun he => hx (he ▸ hx')
        simp [endClock, hne]
      rw [Finset.sum_eq_zero hzero]
      exact mul_nonneg (exp_pos _).le (hf _)
  linarith only [tel, bound]

private theorem averageRate {S I : Type} (A : Finset S)
    (u : S → ℝ) (j lo hi : S → I → ℝ) (hpos : ∀ x ∈ A, 0 ≤ u x)
    (hbox : ∀ x i, lo x i ≤ hi x i)
    (hcomp : ∀ x ∈ A, ∀ i, lo x i * u x ≤ j x i ∧ j x i ≤ hi x i * u x) :
    ∃ rate : S → I → ℝ, (∀ x i, lo x i ≤ rate x i ∧ rate x i ≤ hi x i) ∧
      ∀ x ∈ A, ∀ i, j x i = u x * rate x i := by
  classical
  refine ⟨fun x i => if x ∈ A ∧ 0 < u x then j x i / u x else lo x i, ?_, ?_⟩
  · intro x i
    dsimp only
    split_ifs with h
    · obtain ⟨hl, hr⟩ := hcomp x h.1 i
      exact ⟨(le_div_iff₀ h.2).mpr hl, (div_le_iff₀ h.2).mpr hr⟩
    · exact ⟨le_rfl, hbox x i⟩
  · intro x hx i
    dsimp only
    split_ifs with h
    · exact (mul_div_cancel₀ _ h.2.ne').symm
    · have hu := le_antisymm (le_of_not_gt (fun hu => h ⟨hx, hu⟩)) (hpos x hx)
      obtain ⟨hl, hr⟩ := hcomp x hx i
      rw [hu, zero_mul]
      rw [hu, mul_zero] at hr hl
      exact le_antisymm hr hl

private theorem meanBalance {Ω S I : Type} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A F : Finset S)
    (U V : S → Ω → ℝ) (J : S → I → Ω → ℝ) (s : S)
    (dest : S → I → S) (rate : S → I → ℝ) (c : ℝ) (f : S → ℝ)
    (hu : ∀ x ∈ A, Integrable (U x) μ) (hv : ∀ x ∈ F, Integrable (V x) μ)
    (hj : ∀ x ∈ A, ∀ i, Integrable (J x i) μ)
    (he : ∀ x ∈ A, ∀ i, (∫ ω, J x i ω ∂μ) = (∫ ω, U x ω ∂μ) * rate x i)
    (hp : ∀ ω, (∑ x ∈ F, V x ω * f x) ≤ f s +
      ∑ x ∈ A, ((∑ i, J x i ω * (f (dest x i) - f x)) - U x ω * (c * f x))) :
    (∑ x ∈ F, (∫ ω, V x ω ∂μ) * f x) ≤ f s +
      ∑ x ∈ A, (∫ ω, U x ω ∂μ) * (drift rate dest f x - c * f x) := by
  have h1 (x : S) (h : x ∈ F) : Integrable (fun ω => V x ω * f x) μ :=
    (hv x h).mul_const _
  have h2 (x : S) (h : x ∈ A) (i : I) (_ : i ∈ (@univ I _)) :
      Integrable (fun ω => J x i ω * (f (dest x i) - f x)) μ := (hj x h i).mul_const _
  have h3 (x : S) (h : x ∈ A) : Integrable (fun ω =>
      (∑ i, J x i ω * (f (dest x i) - f x)) - U x ω * (c * f x)) μ :=
    (integrable_finsetSum univ (h2 x h)).sub ((hu x h).mul_const _)
  have h := integral_mono (integrable_finsetSum F h1)
    ((integrable_const (f s)).add (integrable_finsetSum A h3)) hp
  simp only [Pi.add_apply] at h
  rw [integral_finsetSum F h1, integral_add (integrable_const _) (integrable_finsetSum A h3),
    integral_finsetSum A h3, integral_const, probReal_univ, one_smul] at h
  simp only [integral_mul_const] at h
  refine h.trans (le_of_eq (congrArg (f s + ·) ?_))
  apply Finset.sum_congr rfl
  intro x hx
  rw [integral_sub (integrable_finsetSum univ (h2 x hx)) ((hu x hx).mul_const _),
    integral_finsetSum univ (h2 x hx), integral_mul_const, drift, mul_sub, Finset.mul_sum]
  apply congrArg (· - (∫ ω, U x ω ∂μ) * (c * f x))
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_mul_const, he x hx i, mul_assoc]

private theorem rawHit {Ω S : Type} [MeasurableSpace Ω] [DecidableEq S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Finset S)
    (n : Ω → ℕ) (X : Ω → ℕ → S) (T : Ω → ℕ → ℝ) (c H : ℝ)
    (hc : 0 < c) (hT : ∀ ω, T ω (n ω + 1) ≤ H)
    (hevent : MeasurableSet {ω | X ω (n ω) ∈ F})
    (hv : ∀ x ∈ F, Integrable (fun ω => endClock c x (n ω) (X ω) (T ω)) μ) :
    μ.real {ω | X ω (n ω) ∈ F} ≤ exp (c * H) *
      ∑ x ∈ F, ∫ ω, endClock c x (n ω) (X ω) (T ω) ∂μ := by
  rw [← integral_indicator_one hevent, ← integral_finsetSum F hv, ← integral_const_mul]
  apply integral_mono ((integrable_const (1 : ℝ)).indicator hevent)
    ((integrable_finsetSum F hv).const_mul _)
  intro ω
  by_cases hx : X ω (n ω) ∈ F
  · rw [Set.indicator_of_mem (show ω ∈ {ω | X ω (n ω) ∈ F} from hx)]
    dsimp only
    rw [Finset.sum_eq_single_of_mem (X ω (n ω)) hx]
    · simp only [endClock, ↓reduceIte, ← exp_add]
      exact Real.one_le_exp_iff.mpr (by linarith [mul_le_mul_of_nonneg_left (hT ω) hc.le])
    · intro x _ hne
      simp [endClock, hne]
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | X ω (n ω) ∈ F} from hx)]
    apply mul_nonneg (exp_pos _).le
    apply Finset.sum_nonneg
    intro x _
    unfold endClock
    split <;> positivity

/-- **Section 3, stochastic input to the crossing bound.** Each finite trajectory
starts at s, follows the marked jumps from A and stops on its first hit of the
disjoint set F or at H. Assume integrability and the label-by-label comparison
of expected discounted counts with the rate box times expected discounted
occupation. Then some rates in that box give Occupation for these expected
weights. The actual probability of hitting F by H is bounded by exp(cH) times
the total discounted hit weight. No Markov property is required. -/
theorem discounted_paths {Ω S I : Type} [MeasurableSpace Ω] [Fintype I]
    [DecidableEq S] [DecidableEq I] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : Ω → ℕ) (X : Ω → ℕ → S) (L : Ω → ℕ → I) (T : Ω → ℕ → ℝ)
    (A F : Finset S) (s : S) (dest : S → I → S) (lo hi : S → I → ℝ) (c H : ℝ)
    (hc : 0 < c) (_hAF : Disjoint A F) (hbox : ∀ x i, lo x i ≤ hi x i)
    (hinit : ∀ ω, X ω 0 = s ∧ T ω 0 = 0)
    (hjump : ∀ ω, ∀ j < n ω, X ω j ∈ A ∧ X ω (j+1) = dest (X ω j) (L ω j))
    (htime : ∀ ω, ∀ j ≤ n ω, T ω j ≤ T ω (j+1))
    (hstop : ∀ ω, T ω (n ω + 1) ≤ H ∧
      ((X ω (n ω) ∈ A ∧ T ω (n ω + 1) = H) ∨
       (X ω (n ω) ∈ F ∧ T ω (n ω + 1) = T ω (n ω))))
    (hmeas : MeasurableSet {ω | X ω (n ω) ∈ F})
    (hu : ∀ x ∈ A, Integrable (fun ω => heldClock c x (n ω) (X ω) (T ω)) μ)
    (hv : ∀ x ∈ F, Integrable (fun ω => endClock c x (n ω) (X ω) (T ω)) μ)
    (hj : ∀ x ∈ A, ∀ i, Integrable (fun ω => markedClock c x i (n ω) (X ω) (L ω) (T ω)) μ)
    (hcomp : ∀ x ∈ A, ∀ i,
      let u := ∫ ω, heldClock c x (n ω) (X ω) (T ω) ∂μ
      let j := ∫ ω, markedClock c x i (n ω) (X ω) (L ω) (T ω) ∂μ
      lo x i * u ≤ j ∧ j ≤ hi x i * u) :
    ∃ rate : S → I → ℝ, (∀ x i, lo x i ≤ rate x i ∧ rate x i ≤ hi x i) ∧
      Occupation rate dest s A F
        (fun x => ∫ ω, heldClock c x (n ω) (X ω) (T ω) ∂μ)
        (fun x => ∫ ω, endClock c x (n ω) (X ω) (T ω) ∂μ) c ∧
      μ.real {ω | X ω (n ω) ∈ F} ≤ exp (c * H) *
        ∑ x ∈ F, ∫ ω, endClock c x (n ω) (X ω) (T ω) ∂μ := by
  let U (x : S) (ω : Ω) := heldClock c x (n ω) (X ω) (T ω)
  let V (x : S) (ω : Ω) := endClock c x (n ω) (X ω) (T ω)
  let J (x : S) (i : I) (ω : Ω) := markedClock c x i (n ω) (X ω) (L ω) (T ω)
  have hpos (x : S) (_ : x ∈ A) : 0 ≤ ∫ ω, U x ω ∂μ := by
    apply integral_nonneg
    intro ω
    apply Finset.sum_nonneg
    intro j hj'
    split
    · apply div_nonneg _ hc.le
      apply sub_nonneg.mpr
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left (htime ω j (Nat.le_of_lt_succ (mem_range.mp hj')))
        (neg_nonpos.mpr hc.le)
    · exact le_rfl
  obtain ⟨rate, hr, he⟩ := averageRate A (fun x => ∫ ω, U x ω ∂μ)
    (fun x i => ∫ ω, J x i ω ∂μ) lo hi hpos hbox hcomp
  refine ⟨rate, hr, ⟨hpos, ?_, ?_⟩, rawHit μ F n X T c H hc (fun ω => (hstop ω).1) hmeas hv⟩
  · intro x _
    apply integral_nonneg
    intro ω
    dsimp only [endClock]
    split <;> positivity
  · intro f hf
    apply meanBalance μ A F U V J s dest rate c f hu hv hj he
    intro ω
    rw [← (hinit ω).1]
    apply pathBalance c (n ω) (X ω) (L ω) (T ω) A F dest f hc (hinit ω).2 hf (hjump ω)
    intro hx
    rcases (hstop ω).2 with h | h
    · exact (hx h.1).elim
    · exact h.2

end SharpTailsProofs

end
