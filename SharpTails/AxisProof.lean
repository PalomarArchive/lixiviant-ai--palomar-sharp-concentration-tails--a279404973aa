module

public import SharpTails.MakeMove
public import SharpTails.FastAll

@[expose] public section

noncomputable section

namespace SharpTailsProofs.Pricing.Graph

open Finset

variable {d : ℕ} {E : Type} [Fintype E] (G : Graph d E)

def certified (a : Axis d) : Prop :=
  ∃ b B δ T₀, G.AxisMoves a b B δ T₀

theorem complete_axis (u : Fin d → ℝ) (P : Partition (G.ix u))
    (k : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (mass : ∀ e, ∑ i, G.a e i = ∑ i, G.b e i) :
    ∃ N : ℕ, ∀ a : Axis d, N ≤ a.D → ∀ f : ℝ →ₗ[ℚ] ℝ,
      a.dir = f ∘ u → G.CutScores u P f δ →
      G.HasWords a (fun x => f (G.height u x)) k → G.certified a := by
  classical
  obtain ⟨K,fast⟩ := G.all_fast u mass P
  obtain ⟨N,small⟩ := G.small_steps δ hδ (K+k)
  refine ⟨N,?_⟩
  intro a ha f dir cuts words
  let b := fun x => f (G.height u x)
  let V := ((G.height_fin u).image f).toFinset
  have cov (x) : b x ∈ V := Set.Finite.mem_toFinset _ |>.mpr
    (Set.mem_image_of_mem f (Set.mem_range_self x))
  obtain ⟨M,hM⟩ := (V.finite_toSet.image (fun t => |t|)).bddAbove
  have hb (x) : |b x| ≤ |M| := (hM ⟨b x,cov x,rfl⟩).trans (le_abs_self _)
  refine ⟨b,|M|,δ,N,abs_nonneg _,hδ,hb,?_⟩
  intro T hT U types
  let w := fun x : ↥U => remainderVec a x.val
  obtain ⟨ρ,hρ,build⟩ := fast w (remainder_types a types)
  let L : Iter.Limits := ⟨|M|,δ,ρ,|f (P.h P.m)|,K+k+P.m+V.card,abs_nonneg _,hδ,hρ,abs_nonneg _⟩
  refine ⟨L,rfl,rfl,?_⟩
  intro z hz
  by_cases same : reduce T z a = z
  · exact .inl same
  right
  obtain ⟨C,hC,cost,powers⟩ := small a ha T hT z same
  let D := δ*weight (reduce T z a)/1000
  have hn : 0 ≤ D := div_nonneg (mul_nonneg hδ.le (weight_nonneg _)) (by norm_num)
  have hc : ((k:ℝ)+1)*C ≤ D := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hC) cost
    exact add_le_add (Nat.cast_le.mpr (Nat.le_add_left _ _)) le_rfl
  have hf : ∀ e : G.Occ, (K:ℝ) * |score (w ⟨z,hz⟩) 1 (G.dst e.2.val) -
      score (w ⟨z,hz⟩) 1 (G.src e.2.val)| ≤ D := by
    intro e
    have bound : (K:ℝ) ≤ ((K+k:ℕ):ℝ)+1 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    exact (mul_le_mul (show (K:ℝ) ≤ _ from bound) (powers e.2.val).2.2
      (abs_nonneg _) (by positivity)).trans cost
  have hL : L.L = K+k+P.m+V.card := rfl
  exact G.build_move u P a f dir L cuts hδ' (by omega) (le_abs_self _) V (by omega)
    cov hb k (by omega) words z T C hC powers hc
    (build ⟨z,hz⟩ L.L D (by omega) hn hf)

end SharpTailsProofs.Pricing.Graph
