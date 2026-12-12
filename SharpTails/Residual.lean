module

public import SharpTails.PriceRows
public import SharpTails.Residues

@[expose] public section

noncomputable section

namespace SharpTailsProofs.Pricing

open Finset

variable {d : ℕ} {E : Type}

def remainderVec (a : Axis d) (z : Price d) (i : Fin d) : ℝ :=
  z.val i - weight z * a.dir i

theorem remainder_types (a : Axis d) {U : Set (Price d)}
    (h : finiteTypes (fun z : ↥U => z.val)) :
    ∀ i, FewResidues (fun z : ↥U => remainderVec a z.val i) := by
  have hw : FewResidues (fun z : ↥U => weight z.val) :=
    FewResidues.total (u := fun z : ↥U => z.val.val) h
  exact fun i => (h i).sub (hw.scale (a.q i))

theorem decompose (a : Axis d) (z : Price d) (c : Cpx d) :
    score z.val 1 c = score (remainderVec a z) 1 c + weight z * dot a.dir c.1 := by
  simp only [score,dot,remainderVec,mul_sub,sum_sub_distrib,mul_sum]
  have e (i) : (c.1 i:ℝ) * (weight z * a.dir i) = weight z * ((c.1 i:ℝ) * a.dir i) := by ring
  simp only [e]
  ring

theorem decompose_reduced (a : Axis d) (T : ℕ) (z : Price d) (c : Cpx d) :
    score (reduce T z a).val 1 c = score (remainderVec a z) 1 c +
      weight (reduce T z a) * dot a.dir c.1 := by
  have he : remainderVec a (reduce T z a) = remainderVec a z := by
    funext i
    unfold remainderVec
    rw [reduce_weight]
    change z.val i - (weight z - reducedSize T a z) * a.dir i - _ = _
    ring
  rw [decompose a (reduce T z a),he]

def magnitude (c : Cpx d) : ℝ := c.2 + ∑ i, (c.1 i:ℝ)

theorem residual_bound (a : Axis d) (z : Price d) (c : Cpx d) :
    |score (remainderVec a z) 1 c| ≤ magnitude c * (1+residual a z) := by
  have hp : 0 ≤ residual a z := sum_nonneg fun _ _ => abs_nonneg _
  have hd : |dot (remainderVec a z) c.1| ≤ (∑ i, (c.1 i:ℝ))*residual a z := by
    apply (abs_sum_le_sum_abs _ _).trans
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun j => |remainderVec a z j|) (fun _ _ => abs_nonneg _) (mem_univ i))
      (Nat.cast_nonneg _)
  unfold score magnitude
  rw [one_mul]
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  nlinarith [show 0 ≤ ∑ i, (c.1 i:ℝ) by positivity]

namespace Graph

variable [Fintype E] (G : Graph d E)

theorem small_steps (δ : ℝ) (hδ : 0 < δ) (K : ℕ) :
    ∃ N : ℕ, ∀ a : Axis d, N ≤ a.D → ∀ T ≥ N, ∀ z : Price d, reduce T z a ≠ z →
      ∃ C : ℝ, 0 ≤ C ∧ ((K:ℝ)+1)*C ≤ δ*weight (reduce T z a)/1000 ∧
        ∀ e, |score (remainderVec a z) 1 (G.src e)| ≤ C ∧
          |score (remainderVec a z) 1 (G.dst e)| ≤ C ∧
          |score (remainderVec a z) 1 (G.dst e) - score (remainderVec a z) 1 (G.src e)| ≤ C := by
  obtain ⟨m,hm⟩ := ((Set.finite_range (fun i => magnitude (G.src i))).union
    (Set.finite_range (fun i => magnitude (G.dst i)))).bddAbove
  let M := |m|
  let A := ((K:ℝ)+1)*(2*M)
  obtain ⟨N,hN⟩ := exists_nat_gt (2000*A/δ)
  have hn := (div_lt_iff₀ hδ).mp hN
  refine ⟨N,?_⟩
  intro a ha T ht z ne
  have hp : 0 ≤ residual a z := sum_nonneg fun _ _ => abs_nonneg _
  have hmn : 0 ≤ M := abs_nonneg _
  have shrink := (size_le T a z).lt_of_ne fun eq => ne (reduce_eq T z a eq)
  unfold reducedSize at shrink
  have eq : weight (reduce T z a) = max (T:ℝ) (a.D * residual a z) := by
    rw [reduce_weight,reducedSize,min_eq_right (by grind :
      max (T:ℝ) (a.D * residual a z) ≤ weight z)]
  refine ⟨2*M*(1+residual a z),by positivity,?_,?_⟩
  · have ht' : (N:ℝ) ≤ weight (reduce T z a) := eq.symm ▸
      (Nat.cast_le.mpr ht).trans (le_max_left _ _)
    have hd' : (N:ℝ)*residual a z ≤ weight (reduce T z a) := by
      rw [eq]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) hp).trans (le_max_right _ _)
    have h₁ := mul_le_mul_of_nonneg_right ht' hδ.le
    have h₂ := mul_le_mul_of_nonneg_right hd' hδ.le
    have h₃ := mul_le_mul_of_nonneg_right hn.le hp
    rw [← mul_assoc]
    change A * _ ≤ _
    linarith
  intro e
  have b (c : Cpx d) (hc : magnitude c ≤ m) :
      |score (remainderVec a z) 1 c| ≤ M*(1+residual a z) :=
    (residual_bound a z c).trans (mul_le_mul_of_nonneg_right
      (hc.trans (le_abs_self _)) (by positivity))
  have s := b _ (hm (Or.inl (Set.mem_range_self e)))
  have t := b _ (hm (Or.inr (Set.mem_range_self e)))
  exact ⟨by linarith [abs_nonneg (score (remainderVec a z) 1 (G.src e))],
    by linarith [abs_nonneg (score (remainderVec a z) 1 (G.dst e))],
    (abs_sub _ _).trans (by linarith)⟩

end Graph
end SharpTailsProofs.Pricing
