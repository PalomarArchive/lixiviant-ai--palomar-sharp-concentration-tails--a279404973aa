module

public import SharpTails.JumpPaste

/-! Reindex the lifted graph without changing the enabled transitions,
degree, multiplicity or coefficient interval. -/

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset Real Pricing

def jumpMapGraph {m : ℕ} {d E : Type} (δ : Fin m ≃ d)
    (a b : E → d → ℕ) (i j : E → ℕ)
    (hc : jumpCycles (fun e => (a e,i e)) (fun e => (b e,j e))) : Graph m E where
  a e t := a e (δ t)
  b e t := b e (δ t)
  i := i
  j := j
  cycles := by
    intro e
    let f : (d → ℕ) × ℕ → Cpx m := fun x => (fun t => x.1 (δ t),x.2)
    refine Relation.ReflTransGen.lift f ?_ _ _ (hc e)
    rintro _ _ ⟨l,rfl,rfl⟩
    exact ⟨l,rfl,rfl⟩

theorem jumpMapDegree {m p : ℕ} {d E : Type} [Fintype d]
    (δ : Fin m ≃ d) (a b : E → d → ℕ) (i j : E → ℕ)
    (hc : jumpCycles (fun e => (a e,i e)) (fun e => (b e,j e)))
    (hdeg : ∀ e, (∑ t, a e t) = p ∧ (∑ t, b e t) = p) :
    let G := jumpMapGraph δ a b i j hc
    ∀ e, (∑ t, G.a e t) = p ∧ (∑ t, G.b e t) = p := by
  intro G e
  exact ⟨(Fintype.sum_equiv δ _ (a e) (fun _ => rfl)).trans (hdeg e).1,
    (Fintype.sum_equiv δ _ (b e) (fun _ => rfl)).trans (hdeg e).2⟩

theorem jumpMapTest {m : ℕ} {d E : Type} [Fintype d] [Fintype E]
    (δ : Fin m ≃ d) (a b : E → d → ℕ) (i j : E → ℕ)
    (hc : jumpCycles (fun e => (a e,i e)) (fun e => (b e,j e))) (r θ : ℝ)
    (h : let G := jumpMapGraph δ a b i j hc
         JumpFullTest G.a G.b G.i G.j r θ) :
    JumpFullTest a b i j r θ := by
  obtain ⟨X₀,hX⟩ := h
  refine ⟨X₀,?_⟩
  intro X hx
  obtain ⟨f,hf,hrow⟩ := hX X hx
  refine ⟨fun x => f (fun t => x (δ t)), fun _ => hf _, ?_⟩
  intro x k hk
  apply le_trans _ (hrow (fun t => x (δ t)) k hk)
  apply le_of_eq
  unfold factorialRow
  apply sum_congr rfl
  intro e _
  rw [← Fintype.prod_equiv δ (fun t => ((x (δ t)).descFactorial (a e (δ t)) : ℝ))
    (fun t => ((x t).descFactorial (a e t) : ℝ)) (fun _ => rfl)]
  rfl

/- The species order is immaterial. Use original coordinates first and eight
fixed auxiliary coordinates last. -/
def jumpIndex (d : ℕ) : Fin (d+8) ≃ (Fin d ⊕ Fin 8) :=
  finSumFinEquiv.symm

def jumpGraph {d : ℕ} {I : Type} (q : ℕ) (y z : I → Fin d → ℕ)
    (h : jumpCycles y z) : Graph (d+8) (I ⊕ Fin d ⊕ Fin d ⊕ Bool) :=
  jumpMapGraph (jumpIndex d) (jumpLiftA q y) (jumpLiftB q z)
    jumpLiftIn jumpLiftOut (jump_lift_cycles h)

theorem jumpGraphDegree {d q : ℕ} {I : Type} (y z : I → Fin d → ℕ)
    (h : jumpCycles y z) (hq : 1 ≤ q) (hy : ∀ e, countStock (y e) ≤ q)
    (hz : ∀ e, countStock (z e) ≤ q) :
    let G := jumpGraph q y z h
    ∀ e, (∑ t, G.a e t) = 2*q+2 ∧ (∑ t, G.b e t) = 2*q+2 :=
  jumpMapDegree (jumpIndex d) _ _ _ _ (jump_lift_cycles h) (jump_degree hq hy hz)

theorem jumpGraphTest {d q : ℕ} {I : Type} [Fintype I] (y z : I → Fin d → ℕ)
    (h : jumpCycles y z) (hq : 1 ≤ q) (hy : ∀ e, countStock (y e) ≤ q)
    (hz : ∀ e, countStock (z e) ≤ q) (θ : ℝ) (ht : 0 < θ)
    (hp : let G := jumpGraph q y z h
          PriceLemma G.a G.b G.i G.j G.active θ) :
    ∀ r : ℝ, 0 ≤ r →
      JumpFullTest (jumpLiftA q y) (jumpLiftB q z) jumpLiftIn jumpLiftOut r θ := by
  intro r hr
  apply jumpMapTest (jumpIndex d) _ _ _ _ (jump_lift_cycles h) r θ
  exact (jumpGraph q y z h).jump_test_of_prices r θ (2*q+2) hr ht
    (jumpGraphDegree y z h hq hy hz) hp

end SharpTailsProofs

end
