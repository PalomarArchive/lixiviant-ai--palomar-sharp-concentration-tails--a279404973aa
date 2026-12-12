module

public import SharpTails.AxisProof
public import SharpTails.IterAttain
public import SharpTails.IterPrice

@[expose] public section

noncomputable section

namespace SharpTailsProofs.Pricing.Graph

variable {d : ℕ} {E : Type} [Fintype E] (G : Graph d E)

theorem certificate_stable (mass : ∀ e, ∑ i, G.a e i = ∑ i, G.b e i) :
    locallyStable G.certified := by
  intro u _
  obtain ⟨P⟩ := partition_exists (G.ix u) ((G.index_fin u).subset Set.subset_union_left)
  obtain ⟨k,A,hA,ε,hε,hW⟩ := G.attaining_words u
  obtain ⟨B,hB,δ,hδ,hδ',gap⟩ := G.cut_stability u P
  obtain ⟨N,cert⟩ := G.complete_axis u P k δ hδ hδ' mass
  refine ⟨A ∪ B,hA.union hB,min ε δ,lt_min hε hδ,N,?_⟩
  rintro a ha _ ⟨f,_,eq,close⟩
  have dir : a.dir = f ∘ u := funext eq
  exact cert a ha f dir (gap f (fun t ht => (lt_min_iff.mp (close t (.inr ht))).2))
    (by
      unfold HasWords enter leave
      rw [dir]
      exact hW f (fun t ht => (lt_min_iff.mp (close t (.inl ht))).1))

theorem all_prices [Nonempty (Fin d)]
    (mass : ∀ e, ∑ i, G.a e i = ∑ i, G.b e i) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ρ →
      PriceLemma G.a G.b G.i G.j G.active (1-ε) := by
  classical
  choose b hb using (fun a : {a // G.certified a} => show ∃ b B δ T₀,
    G.AxisMoves a.val b B δ T₀ from a.property)
  exact G.price_lemma G.certified (G.certificate_stable mass) b hb

end SharpTailsProofs.Pricing.Graph
