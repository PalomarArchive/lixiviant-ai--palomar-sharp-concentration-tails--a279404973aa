module

public import SharpTails.IterSchedule
public import SharpTails.FamilyUniform

@[expose] public section

noncomputable section

namespace SharpTailsProofs.Pricing
namespace Graph

open Real Finset

variable {d : ℕ} {E : Type} [Fintype E] (G : Graph d E)

def extend (g : ↥G.active → ℝ) (x : Stock d) : ℝ := by
  classical
  exact if h : x ∈ G.active then g ⟨x,h⟩ else 0

theorem extend_eq (g : ↥G.active → ℝ) (x : ↥G.active) : G.extend g x.val = g x := by
  simp [extend,x.property]

theorem drift_eq (g : ↥G.active → ℝ) (z : Price d) (X θ : ℝ) (e : G.Occ) :
    Iter.drift G.rows (G.price z) X θ g e =
      reducedDrift G.a G.b G.i G.j X (θ*X) z.val (G.extend g) e.1.val e.2.val := by
  have h := G.extend_eq g (G.rows.r e)
  change G.extend g (e.1.val-G.a e.2.val+G.b e.2.val) = _ at h
  unfold reducedDrift
  dsimp only
  rw [G.extend_eq,h]
  simp only [Iter.drift,price,score,src,dst,one_mul]
  rfl

private theorem row_eq (g : ↥G.active → ℝ) (z : Price d) (X θ : ℝ) (x : ↥G.active) (c : E → ℝ) :
    (∑ e ∈ G.rows.I x, c e.2.val * Iter.drift G.rows (G.price z) X θ g e) =
      ∑ e ∈ G.edges x.val, c e * reducedDrift G.a G.b G.i G.j X (θ*X) z.val
        (G.extend g) x.val e := by
  change (∑ e ∈ G.row x, _) = _
  rw [row,sum_map]
  simp only [G.drift_eq]
  exact Finset.sum_attach (G.edges x.val) (fun e => c e * reducedDrift G.a G.b G.i G.j
    X (θ*X) z.val (G.extend g) x.val e)

theorem graph_test (g B : ↥G.active → ℝ) (z : Price d) (X θ η K C : ℝ)
    (q : Iter.Test G.rows (G.price z) X θ η K C B g) :
    ∀ l ∈ G.active, 0 < G.extend g l ∧
      (∀ e ∈ G.edges l,
        |reducedDrift G.a G.b G.i G.j X (θ*X) z.val (G.extend g) l e| ≤
          exp (G.extend B l + K*X)) ∧
      ∀ c : E → ℝ, (∀ e ∈ G.edges l, exp (-η*X) ≤ c e ∧ c e ≤ exp (η*X)) →
        ∑ e ∈ G.edges l, c e * reducedDrift G.a G.b G.i G.j X (θ*X) z.val
          (G.extend g) l e ≤ -exp (G.extend B l - K*X) := by
  intro l hl
  let x : ↥G.active := ⟨l,hl⟩
  rw [show G.extend g l = g x from G.extend_eq _ x, show G.extend B l = B x from G.extend_eq _ x]
  refine ⟨q.pos x,?_,?_⟩
  · intro e he
    have h := q.individual ⟨x,e,he⟩
    rw [G.drift_eq] at h
    exact h
  · intro c hc
    rw [← G.row_eq g z X θ x c]
    refine q.row x (fun e => c e.2.val) ?_
    intro e he
    have hx : e.1 = x := G.rows.src x e he
    exact hc _ (by change _ ∈ G.edges x.val; rw [← hx]; exact e.2.property)

def fracSet (v : Fin d → ℝ) : Set (Price d) := {z | ∀ i, Int.fract (z.val i) = v i}

theorem frac_finite (v : Fin d → ℝ) :
    finiteTypes (fun u : ↥(fracSet v) => u.val) := by
  intro i
  refine ⟨{v i},Set.finite_singleton _,fun z => ⟨v i,rfl,⌊z.val.val i⌋,?_⟩⟩
  rw [← z.property i,Int.fract_add_floor]

def fullBudget (H : Price d → ↥G.active → ℝ) (X : ℝ) (u : Fin d → ℝ) :
    Stock d → ℝ := by
  classical
  exact if hu : ∀ i, 0 ≤ u i then G.extend (fun x => X*H ⟨u,hu⟩ x) else fun _ => 0

theorem full_eq (H : Price d → ↥G.active → ℝ) (X : ℝ) (u : Price d) :
    G.fullBudget H X u.val = G.extend (fun x => X*H u x) := by
  simp [fullBudget,u.property]

theorem price_of_uniform [Nonempty (Fin d)] (H : Price d → ↥G.active → ℝ)
    (ε K C : ℝ) (hk : 0 ≤ K) (hc : 0 ≤ C)
    (lip : ∀ u v x, |H u x-H v x| ≤ C*priceDist u v)
    (test : ∀ v, Iter.Uniform G.rows G.price ε K H (fracSet v)) :
    PriceLemma G.a G.b G.i G.j G.active (1-ε) := by
  let k := max K (C*d)
  refine ⟨k,G.fullBudget H,hk.trans (le_max_left _ _),?_,?_⟩
  · intro X hX l hl u v hu hv D hd
    let x : ↥G.active := ⟨l,hl⟩
    let y : Price d := ⟨u,hu⟩
    let z : Price d := ⟨v,hv⟩
    have he : ∀ t : Price d, G.fullBudget H X t.val l = X*H t x := by
      intro t
      rw [G.full_eq]
      exact G.extend_eq _ x
    have h : priceDist y z ≤ d*D := by
      apply le_trans (sum_le_card_nsmul _ _ D (fun i _ => hd i))
      rw [nsmul_eq_mul,card_univ,Fintype.card_fin]
    have hD := (abs_nonneg _).trans (hd (Classical.arbitrary (Fin d)))
    have hx : 0 ≤ X := by linarith
    rw [he y,he z,← mul_sub]
    apply le_trans (mul_le_mul_of_nonneg_left (((le_abs_self _).trans
      (lip y z x)).trans (mul_le_mul_of_nonneg_left h hc)) hx)
    linarith only [mul_le_mul_of_nonneg_right
      (show C*d ≤ k from le_max_right _ _) (mul_nonneg hx hD)]
  · intro v
    obtain ⟨η,A,X₀,hη,_,_,hx,h⟩ := test v
    refine ⟨η,X₀,hη,fun X hX u hu hv => ?_⟩
    let z : Price d := ⟨u,hu⟩
    obtain ⟨g,q⟩ := h X hX z hv
    refine ⟨G.extend g,?_⟩
    rw [G.full_eq H X z]
    exact G.graph_test g _ z _ _ _ _ _
      (q.weaken (by linarith) le_rfl (show K ≤ k from le_max_left _ _) le_rfl)

end Graph
end SharpTailsProofs.Pricing
