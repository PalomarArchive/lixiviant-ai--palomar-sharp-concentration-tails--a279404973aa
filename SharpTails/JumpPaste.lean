module

public import SharpTails.JumpBox
public import SharpTails.Activity
public import SharpTails.FamilyUniform

/-! Pasting the tests across populations and inactive classes. -/

@[expose] public section

noncomputable section

namespace SharpTailsProofs.Pricing.Graph

open Finset Real Relation

variable {d : ℕ} {E : Type} [Fintype E] (G : Graph d E)

private theorem offset {x y : Stock d} {u v : ℝ}
    (p : G.walk (x,u) (y,v)) (w : ℝ) : G.walk (x,u+w) (y,v+w) := by
  have q := G.reverse p 0
  simp only [add_zero] at q
  exact G.reverse q w

private theorem negative_back {x y : Stock d} {u : ℝ}
    (p : G.walk (x,0) (y,u)) (h : y ∈ G.active) : x ∈ G.active := by
  obtain ⟨v,hv,q⟩ := h
  have q' := G.offset q u
  have p' := G.reverse p v
  simp only [zero_add] at q' p'
  rw [add_comm v u] at q'
  exact ⟨v,hv,(p.trans q').trans p'⟩

private theorem path_unique {x y : Stock d} {u v : ℝ} (h : y ∉ G.active)
    (p : G.walk (x,0) (y,u)) (q : G.walk (x,0) (y,v)) : u = v := by
  have hle (a b : ℝ) (ha : G.walk (x,0) (y,a)) (hb : G.walk (x,0) (y,b)) : a ≤ b := by
    by_contra! hh
    have hp := G.reverse ha (-a)
    have hq := G.offset hb (-a)
    simp only [add_neg_cancel, zero_add] at hp hq
    exact h ⟨b + -a, by linarith, hp.trans hq⟩
  exact le_antisymm (hle u v p q) (hle v u q p)

/- Every inactive class admits a consistent potential. We choose a common root by
extensional equality of the sets of starting stocks of walks into neighbors. -/
theorem jump_potential :
    ∃ P : Stock d → ℝ, ∀ x ∉ G.active, ∀ e ∈ G.edges x,
      x - G.a e + G.b e ∉ G.active ∧
      P (x - G.a e + G.b e) = P x + ((G.j e : ℝ) - G.i e) := by
  classical
  let starts := fun x : Stock d => {s : Stock d | ∃ v : ℝ, G.walk (s,0) (x,v)}
  let base := fun x => Classical.epsilon (fun s => s ∈ starts x)
  have hb (x : Stock d) : ∃ v : ℝ, G.walk (base x,0) (x,v) :=
    Classical.epsilon_spec (show ∃ s, s ∈ starts x from ⟨x,0,.refl⟩)
  choose P hp using hb
  refine ⟨P, ?_⟩
  intro x hx e he
  let y := x - G.a e + G.b e
  let u := (G.j e : ℝ) - G.i e
  have p : G.walk (x,0) (y,u) := .single ⟨e,he,(G.enabled x e).mp he,rfl,(zero_add _).symm⟩
  have hy : y ∉ G.active := fun h => hx (G.negative_back p h)
  have hs : starts x = starts y := by
    ext z
    constructor
    · rintro ⟨v,q⟩
      have pp := G.offset p v
      rw [zero_add] at pp
      exact ⟨_,q.trans pp⟩
    · rintro ⟨v,q⟩
      have pp := G.reverse p (v-u)
      dsimp only at pp
      rw [show u + (v-u) = v by ring] at pp
      exact ⟨_,q.trans pp⟩
  have hbase : base x = base y := by unfold base; rw [hs]
  have h := hp x
  rw [hbase] at h
  have pp := G.offset p (P x)
  rw [zero_add, add_comm u] at pp
  exact ⟨hy, G.path_unique hy (hp y) (h.trans pp)⟩

private theorem degree_preserved {p : ℕ}
    (hdeg : ∀ e, (∑ t, G.a e t) = p ∧ (∑ t, G.b e t) = p)
    (x : Stock d) (e : E) (he : e ∈ G.edges x) :
    (∑ t, (x - G.a e + G.b e) t) = ∑ t, x t := by
  apply Nat.add_right_cancel (m := ∑ t, G.a e t)
  have hb : (∑ t, G.a e t) = ∑ t, G.b e t := (hdeg e).1.trans (hdeg e).2.symm
  calc
    _ = (∑ t, x t) + ∑ t, G.b e t := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro t _
      simp only [Pi.add_apply, Pi.sub_apply]
      have h : G.a e t ≤ x t := (G.enabled x e).mp he t
      omega
    _ = _ := by rw [hb]

/- Price estimates on active stocks suffice for a single positive function on all
stocks. The argument uses conservation, exact potentials and disabled factors. -/
theorem jump_test_of_prices [Nonempty (Fin d)] (r θ : ℝ) (p : ℕ)
    (hr : 0 ≤ r) (ht : 0 < θ)
    (degree : ∀ e, (∑ t, G.a e t) = p ∧ (∑ t, G.b e t) = p)
    (prices : PriceLemma G.a G.b G.i G.j G.active θ) :
    JumpFullTest G.a G.b G.i G.j r θ := by
  classical
  obtain ⟨X₀,hX⟩ := uniform_of_price_lemma G.a G.b G.i G.j G.active r θ p hr ht degree prices
  obtain ⟨P,hP⟩ := G.jump_potential
  refine ⟨X₀,?_⟩
  intro X hx
  choose h hh using hX X hx
  let f := fun x : Stock d => if x ∈ G.active then h (∑ t, x t) x else exp (-(θ*X)*P x)
  refine ⟨f, ?_, ?_⟩
  · intro x
    unfold f
    split_ifs with ha
    · exact (hh _ x ha le_rfl).1
    · exact exp_pos _
  intro x k hk
  have eq : factorialRow (fun _ => univ) G.a G.b G.i G.j X (θ*X) k x f =
      factorialRow G.edges G.a G.b G.i G.j X (θ*X) k x f := by
    unfold factorialRow
    symm
    apply sum_subset (subset_univ _)
    intro e _ he
    have hzero := jump_fall_disabled x (G.a e) (mt (G.enabled x e).mpr he)
    unfold jumpFall at hzero
    simp [hzero]
  rw [eq]
  by_cases ha : x ∈ G.active
  · have htest := (hh _ x ha (le_refl (∑ t, x t))).2 k (fun e _ => hk e)
    apply le_trans _ htest
    apply le_of_eq
    unfold factorialRow
    apply sum_congr rfl
    intro e he
    simp only [f, ha, G.target ha he, G.degree_preserved degree x e he, ↓reduceIte]
  · unfold factorialRow
    apply sum_nonpos
    intro e he
    obtain ⟨hy, hp⟩ := hP x ha e he
    simp only [f, ha, hy, ↓reduceIte, hp, ← exp_add]
    rw [show θ * X * ((G.j e : ℝ) - G.i e) + -(θ * X) * (P x + ((G.j e : ℝ) - G.i e)) =
      -(θ * X)*P x by ring]
    simp

end SharpTailsProofs.Pricing.Graph

end
