module

public import SharpTails.IterAttainShift

@[expose] public section

noncomputable section

namespace SharpTailsProofs.Pricing
namespace Graph

open Real Finset

variable {d : ℕ} {E : Type} [Fintype E] (G : Graph d E)

private theorem finite_sources (u : Fin d → ℝ) :
    ∃ P : Set (Stock d), P.Finite ∧ (∀ x ∈ P,
      Nonempty (G.Trace u x (bestBudget (G.firing u 0) x))) ∧
      ∀ y : ↥G.active, ∃ x ∈ P, x ≤ y.val ∧
        bestBudget (G.firing u 0) y.val = bestBudget (G.firing u 0) x := by
  let b := bestBudget (G.firing u 0)
  obtain ⟨att,fin,_⟩ := active_records (G.firing u 0) _ (Set.finite_range _)
    (G.scores _ _) (G.lift _ _) (G.back _ _)
  rw [G.active_eq u 0 le_rfl] at att fin
  have has (r : ℝ) := basis_below (fun x => x ∈ G.active ∧ b x = r)
  choose P hP hp cov using has
  refine ⟨_,fin.biUnion (fun r _ => hP r),?_,?_⟩
  · intro x hx
    obtain ⟨r,_,h⟩ := Set.mem_iUnion₂.mp hx
    exact G.trace_of_escape u x _ (att x (hp r x h).1).1
  · intro y
    obtain ⟨x,hx,hle⟩ := cov (b y.val) y.val ⟨y.property,rfl⟩
    exact ⟨x,Set.mem_iUnion₂.mpr ⟨b y.val,⟨y.val,y.property,rfl⟩,hx⟩,hle,(hp _ _ hx).2.symm⟩

private theorem secure_gaps (S : Set ℝ) (hs : S.Finite) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f : ℝ →ₗ[ℚ] ℝ, (∀ t ∈ S, |f t-t| < ε) →
      ∀ s ∈ S, 0 ≤ s → 0 ≤ f s := by
  induction S,hs using Set.Finite.induction_on with
  | empty => exact ⟨1,one_pos,fun _ _ _ h => False.elim h⟩
  | @insert x S _ _ ih =>
    obtain ⟨ε,he,h⟩ := ih
    let δ := if 0 < x then x else 1
    have hd : 0 < δ := by unfold δ; split <;> positivity
    refine ⟨min δ ε,lt_min hd he,?_⟩
    intro f hf s hs hn
    rcases Set.mem_insert_iff.mp hs with rfl|hs
    · rcases hn.eq_or_lt with h'|h'
      · rw [← h',map_zero]
      have hδ := (abs_lt.mp ((hf _ (Set.mem_insert _ _)).trans_le (min_le_left _ _))).1
      unfold δ at hδ
      rw [ite_eq_left h'] at hδ
      linarith
    exact h f (fun t ht => (hf _ (Set.mem_insert_of_mem _ ht)).trans_le
      (min_le_right _ _)) s hs hn

theorem attaining_words (u : Fin d → ℝ) :
    ∃ L : ℕ, ∃ B : Set ℝ, B.Finite ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ f : ℝ →ₗ[ℚ] ℝ,
    (∀ t ∈ B, |f t-t| < ε) → ∀ w : Fin d → ℝ, ∀ C ≥ 0,
    (∀ e : E, |score w 1 (G.dst e)-score w 1 (G.src e)| ≤ C) →
    ∀ y : ↥G.active, ∃ (n c : ℕ) (p : ℕ → ↥G.active) (e : ℕ → G.Occ) (A W : ℕ → ℝ),
      n ≤ L ∧ c < n ∧ p 0 = y ∧ p n = p c ∧ A 0 = 0 ∧ W 0 = 0 ∧
      A n ≤ A c - 1 ∧ W n = W c ∧
      ∀ i < n, G.rows.l (e i) = p i ∧ G.rows.r (e i) = p (i+1) ∧
        A (i+1) = A i + (score w 1 (G.dst (e i).2.val)-score w 1 (G.src (e i).2.val)) ∧
        W (i+1) = W i + (dot (f ∘ u) (G.b (e i).2.val)-dot (f ∘ u) (G.a (e i).2.val)) ∧
        f (bestBudget (G.firing u 0) y.val) + W i ≤ dot (f ∘ u) (G.a (e i).2.val) ∧ A i ≤ L*C := by
  classical
  obtain ⟨P,hP,exist,cov⟩ := G.finite_sources u
  let t := fun x : ↥P => Classical.choice (exist x.val x.property)
  let _ := hP.fintype
  obtain ⟨L,hL⟩ := (Set.finite_range (fun x => (t x).n)).bddAbove
  have fin : (⋃ x : ↥P, G.gapSet (t x)).Finite := Set.finite_iUnion fun x => Set.finite_range _
  obtain ⟨ε,hε,sec⟩ := secure_gaps _ fin
  refine ⟨L,_,fin,ε,hε,?_⟩
  intro f hf w C hc hs y
  obtain ⟨x,hx,hle,he⟩ := cov y
  let a : ↥P := ⟨x,hx⟩
  rw [he]
  apply G.translated_trace (t a) L (hL ⟨a,rfl⟩) f _ w C hc hs y (y.val-x)
    (funext fun j => (Nat.add_sub_of_le (hle j)).symm)
  intro s h
  apply sec f hf s (Set.mem_iUnion.mpr ⟨a,h⟩)
  obtain ⟨i,rfl⟩ := h
  obtain ⟨_,_,_,h',_⟩ := (t a).step i i.isLt
  exact sub_nonneg.mpr h'

end Graph
end SharpTailsProofs.Pricing
