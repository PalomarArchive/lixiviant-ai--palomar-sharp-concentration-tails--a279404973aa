module

public import SharpTails.IterBridge
public import SharpTails.Terminal

@[expose] public section

noncomputable section

namespace SharpTailsProofs.Pricing
namespace Graph

open Real Finset

variable {d : ℕ} {E : Type} [Fintype E] (G : Graph d E)

private theorem finite_end {Good : Axis d → Prop} (l : List {a // Good a}) (T : ℕ)
    (endpt : ∀ u, weight (l.foldl (axisStep T) u) ≤ T) (v : Fin d → ℝ) :
    ((fun u => l.foldl (axisStep T) u) '' fracSet v).Finite := by
  have ht : finiteTypes (fun u : ↥(fracSet v) => l.foldl (axisStep T) u.val) :=
    finiteTypes.after (fun a : {a // Good a} => a.val) T l (frac_finite v)
  rw [Set.image_eq_range]
  exact ht.finite_image T (fun u => endpt u.val)

theorem price_lemma [Nonempty (Fin d)] (Good : Axis d → Prop) (stable : locallyStable Good)
    (rec : {a // Good a} → ↥G.active → ℝ)
    (moves : ∀ a, ∃ B δ T₀, G.AxisMoves a.val (rec a) B δ T₀) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ρ →
      PriceLemma G.a G.b G.i G.j G.active (1-ε) := by
  obtain ⟨l,T,B,δ,M,hB,hδ,hM,endpt,hb,hle,dispatch⟩ := G.scheduled_bounds rec stable moves
  obtain ⟨η,hη,term⟩ := G.terminal_uniform T
  refine ⟨min η (min (1/2) (δ/1000/(1+B))),lt_min hη (lt_min (by norm_num) (by positivity)),
    fun ε he hs => ?_⟩
  simp only [le_min_iff] at hs
  apply G.price_of_uniform (Iter.budget G.price (axisStep T) rec ε l) ε (3+l.length)
    (ε*Iter.lipBound B M l.length) (by positivity)
    (mul_nonneg he.le (Iter.lipBound_nonneg hM hB _))
    (Iter.budget_lip G.price (axisStep T) rec B M priceDist he.le hB hM l weight_lip hle hb)
  intro v
  obtain ⟨H,hH,hδ',adm⟩ := dispatch (fracSet v) (frac_finite v)
  apply Iter.uniform_test G.rows G.price (axisStep T) rec H l (fracSet v) he hs.2.1 _ _ _ adm
  · exact finite_end l T endpt v
  · exact fun u _ => term ε he hs.1 _ (endpt u)
  · rw [hH,hδ']
    linarith only [he,(le_div_iff₀ (by positivity : 0 < 1+B)).mp hs.2.2]
  · intro a _ u
    change weight (reduce T u a.val) ≤ weight u
    rw [reduce_weight]
    exact size_le _ _ _
  · rw [hH]
    exact hb

end Graph
end SharpTailsProofs.Pricing
