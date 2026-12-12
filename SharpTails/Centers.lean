module

public import SharpTails.Walls
public import SharpTails.Rays

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset Filter Topology

variable {d : ℕ}

/-- Sufficient local score stability. Only rational directions obtained by
a common rational-linear map fixing 1 are tested. Such maps preserve every
rational linear equality between coordinates. The minimum width parameter
must be fixed before choosing a particular rational approximation. -/
def locallyStable (G : Axis d → Prop) : Prop :=
  ∀ v ∈ unitPrices d, ∃ B : Set ℝ, B.Finite ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ a : Axis d,
    N ≤ a.D → (∀ i, |a.dir i - v i| < ε) →
    (∃ f : ℝ →ₗ[ℚ] ℝ, f 1 = 1 ∧ (∀ i, a.dir i = f (v i)) ∧ ∀ t ∈ B, |f t - t| < ε) → G a

private theorem nearby_axis (G : Axis d → Prop) (stable : locallyStable G)
    (v : Fin d → ℝ) (hv : v ∈ unitPrices d) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ a, G a ∧ v ∈ axisCone a ∧
      (∀ y ∈ axisCone a, dist y v < ρ) ∧
      (∀ U, rationalSpace U → v ∈ U → a.dir ∈ U) := by
  classical
  obtain ⟨B,hB,ε,hε,N,rule⟩ := stable v hv
  let A := insert ρ (univ.image v |>.filter (0 < ·))
  have ha : ρ ∈ A := mem_insert_self _ _
  let r := A.min' ⟨ρ,ha⟩
  have hr : 0 < r := by
    have ht : r ∈ A := min'_mem A _
    rcases mem_insert.mp ht with he|he
    · exact he.symm ▸ hρ
    exact (mem_filter.mp he).2
  have hrho : r ≤ ρ := min'_le A _ ha
  obtain ⟨k,hk⟩ := exists_nat_gt (2/r)
  let D := max k N
  have hp : 2/r < (D:ℝ) := hk.trans_le (Nat.cast_le.mpr (le_max_left _ _))
  have hD : 0 < (D:ℝ) := lt_trans (by positivity) hp
  have hd : 2 < (D:ℝ)*r := (div_lt_iff₀ hr).mp hp
  let δ := 1 / ((d+1:ℝ)*D)
  have hδ : 0 < δ := by unfold δ; positivity
  let _ := hB.fintype
  obtain ⟨f,hf,rat,good⟩ := rational_retraction (Sum.elim v (fun t : ↥B => t.val))
    (show 0 < min ε (min (r/2) δ) by positivity)
  have ap (i) : |f (v i) - v i| < min ε (min (r/2) δ) := good (.inl i)
  have close (t) (ht : t ∈ B) : |f t - t| < ε :=
    lt_of_lt_of_le (good (.inr ⟨t,ht⟩)) (min_le_left _ _)
  choose q hq using fun i => rat (v i)
  have coord (i) (h : v i ≠ 0) : r/2 < (q i:ℝ) := by
    have hi : v i ∈ A := mem_insert_of_mem
      (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i),(hv.1 i).lt_of_ne (Ne.symm h)⟩)
    have h1 : r ≤ v i := min'_le _ _ hi
    have h2 := (abs_lt.mp (lt_min_iff.mp (lt_min_iff.mp (ap i)).2).1).1
    rw [← hq]
    linarith
  have zero (i) (h : v i = 0) : q i = 0 := by
    have e := hq i
    simp [h] at e
    exact_mod_cast e.symm
  have unit : (fun i => (q i:ℝ)) ∈ unitPrices d := by
    constructor
    · intro i
      by_cases e : v i = 0
      · simp [zero i e]
      exact (by linarith [coord i e] : 0 ≤ (q i:ℝ))
    simp_rw [← hq]
    rw [← map_sum,hv.2,hf]
  have width (i) (hi : q i ≠ 0) : 1 ≤ (D:ℝ)*q i := by
    have lt := coord i (fun e => hi (zero i e))
    nlinarith
  let a : Axis d := ⟨q,D,by exact_mod_cast hD,unit,width⟩
  have equ (i) : a.dir i = f (v i) := (hq i).symm
  refine ⟨a,rule a (le_max_right _ _) (fun i => by rw [equ]; exact (lt_min_iff.mp (ap i)).1)
      ⟨f,hf,equ,close⟩,?_,?_,?_⟩
  · have bd : ∑ i, |v i - a.dir i| ≤ ∑ _i : Fin d, δ := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_sub_comm,equ]
      exact (lt_min_iff.mp (lt_min_iff.mp (ap i)).2).2.le
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at bd
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left bd hD.le)
    unfold δ
    field_simp
    linarith
  · intro y hy
    apply (dist_pi_lt_iff hρ).mpr
    intro i
    rw [Real.dist_eq]
    have hi : |y i-a.dir i| ≤ ∑ j, |y j-a.dir j| :=
      single_le_sum (f := fun j => |y j-a.dir j|) (fun j _ => abs_nonneg _) (mem_univ i)
    have h1 : (D:ℝ)*|y i-a.dir i| < 1 :=
      (mul_le_mul_of_nonneg_left hi hD.le).trans_lt hy
    have h2 : |y i-a.dir i| < r/2 := by
      apply (mul_lt_mul_iff_right₀ hD).mp
      linarith
    have h3 : |a.dir i-v i| < r/2 := by
      rw [equ]
      exact (lt_min_iff.mp (lt_min_iff.mp (ap i)).2).1
    linarith [abs_sub_le (y i) (a.dir i) (v i)]
  intro U hU hu
  rw [show a.dir = fun i => f (v i) from funext equ]
  exact hU f v hu

/-- A locally stable class of directions supplies a common finite schedule
of rational reductions for every cutoff and every nonnegative price. -/
theorem rational_schedule (G : Axis d → Prop) (stable : locallyStable G) :
    ∃ L : List {a // G a}, ∀ (T : ℕ) z,
      weight (L.foldl (fun x a => reduce T x a.val) z) ≤ T := by
  classical
  apply cone_schedule
  intro F hF v hv
  have near : ∀ᶠ y in 𝓝 v, ∀ U ∈ F, y ∈ U → v ∈ U := by
    apply (Finset.eventually_all F).mpr
    intro U _
    by_cases e : v ∈ U
    · exact Eventually.of_forall fun _ _ => e
    have hc := U.closed_of_finiteDimensional.isOpen_compl.mem_nhds e
    exact Eventually.mono hc (fun _ hy h => (hy h).elim)
  obtain ⟨ρ,hρ,sub⟩ := Metric.mem_nhds_iff.mp near
  obtain ⟨a,g,hv',close,inc⟩ := nearby_axis G stable v hv ρ hρ
  exact ⟨a,g,hv',fun U hu y _ hy h => inc U (hF U hu) (sub (close y h) U hu hy)⟩

end SharpTailsProofs
