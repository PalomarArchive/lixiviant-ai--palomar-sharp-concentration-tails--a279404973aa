module

public import SharpTails.PriceProof
public import SharpTails.JumpReindex

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset Real Pricing

private theorem positive_dimension {d E : Type} [Fintype d] [Fintype E] [Nonempty d]
    (a b : E → d → ℕ) (i j : E → ℕ) (p : ℕ)
    (hc : jumpCycles (fun e => (a e,i e)) (fun e => (b e,j e)))
    (hd : ∀ e, (∑ t, a e t) = p ∧ (∑ t, b e t) = p) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ θ : ℝ, 1-ε₀ < θ → θ < 1 →
      ∀ r : ℝ, 0 ≤ r → JumpFullTest a b i j r θ := by
  classical
  let δ := (Fintype.equivFin d).symm
  let G := jumpMapGraph δ a b i j hc
  let _ : Nonempty (Fin (Fintype.card d)) := ⟨δ.symm (Classical.arbitrary d)⟩
  have deg := jumpMapDegree δ a b i j hc hd
  obtain ⟨ρ,hρ,pr⟩ := G.all_prices (fun e => (deg e).1.trans (deg e).2.symm)
  refine ⟨min 1 ρ,lt_min one_pos hρ,?_⟩
  intro θ hθ ht r hr
  have h := pr (1-θ) (by linarith) (by linarith [min_le_right (1:ℝ) ρ])
  rw [sub_sub_cancel] at h
  exact jumpMapTest δ a b i j hc r θ (G.jump_test_of_prices r θ p hr
    (by linarith [min_le_left (1:ℝ) ρ]) deg h)

/-- Theorem 3.1. For a finite weakly reversible graph of pairs (hidden complex,
counter) with common hidden degree, choose the tilt range before the box exp(±r).
For each permitted tilt and r ≥ 0, at each sufficiently high log pressure X one
positive test works for all stocks and all coefficient rows at once. -/
theorem uniform_finite_test {d E : Type} [Fintype d] [Fintype E]
    (a b : E → d → ℕ) (i j : E → ℕ) (p : ℕ)
    (hc : jumpCycles (fun e => (a e,i e)) (fun e => (b e,j e)))
    (hd : ∀ e, (∑ t, a e t) = p ∧ (∑ t, b e t) = p) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ θ : ℝ, 1-ε₀ < θ → θ < 1 → ∀ r : ℝ, 0 ≤ r →
      ∃ X₀ : ℝ, ∀ X ≥ X₀, ∃ f : (d → ℕ) → ℝ, (∀ x, 0 < f x) ∧
        ∀ x, ∀ k : E → ℝ, (∀ e, exp (-r) ≤ k e ∧ k e ≤ exp r) →
          factorialRow (fun _ => univ) a b i j X (θ*X) k x f ≤ 0 := by
  classical
  let pad : (d → ℕ) → Option d → ℕ := fun x t => t.elim 0 x
  let A := fun e => pad (a e)
  let B := fun e => pad (b e)
  have deg (x : d → ℕ) : ∑ t, pad x t = ∑ t, x t := by
    rw [Fintype.sum_option]
    simp [pad]
  have cyc : jumpCycles (fun e => (A e,i e)) (fun e => (B e,j e)) := by
    intro e
    let φ : (d → ℕ) × ℕ → (Option d → ℕ) × ℕ := fun x => (pad x.1,x.2)
    refine Relation.ReflTransGen.lift φ ?_ _ _ (hc e)
    rintro _ _ ⟨u,rfl,rfl⟩
    exact ⟨u,rfl,rfl⟩
  obtain ⟨ε,hε,h⟩ := positive_dimension A B i j p cyc
    (fun e => ⟨(deg _).trans (hd e).1,(deg _).trans (hd e).2⟩)
  refine ⟨ε,hε,?_⟩
  intro θ hθ ht r hr
  obtain ⟨X₀,test⟩ := h θ hθ ht r hr
  refine ⟨X₀,?_⟩
  intro X hX
  obtain ⟨f,hf,row⟩ := test X hX
  refine ⟨fun x => f (pad x),fun x => hf _,?_⟩
  intro x k hk
  apply le_trans _ (row (pad x) k hk)
  apply le_of_eq
  unfold factorialRow
  apply sum_congr rfl
  intro e _
  have shift : pad x - A e + B e = pad (x-a e+b e) := by
    funext t
    cases t <;> simp [A,B,pad]
  rw [shift,Fintype.prod_option]
  simp [A,pad]

end SharpTailsProofs
