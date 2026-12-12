module

public import SharpTails.FastPath

@[expose] public section

noncomputable section

namespace SharpTailsProofs.Pricing.Graph

open Finset Relation

variable {d : ℕ} {E : Type} [Fintype E] (G : Graph d E) (u : Fin d → ℝ)

def height (x : ↥G.active) := bestBudget (G.firing u 0) x.val

def enter (e : G.Occ) := dot u (G.a e.2.val)
def leave (e : G.Occ) := dot u (G.b e.2.val)

def ix (e : G.Occ) := G.enter u e - G.height u (G.rows.l e)
def ox (e : G.Occ) := G.leave u e - G.height u (G.rows.r e)

theorem height_fin : (Set.range (G.height u)).Finite := by
  have h := (active_records _ _ (Set.finite_range _) (G.scores u 0)
    (G.lift u 0) (G.back u 0)).2.1
  rw [G.active_eq _ _ le_rfl] at h
  exact h.subset (by rintro _ ⟨x,rfl⟩; exact ⟨x.val,x.property,rfl⟩)

theorem index_fin : (Set.range (G.ix u) ∪ Set.range (G.ox u)).Finite := by
  let A := (Set.range fun e => dot u (G.a e)) ∪ (Set.range fun e => dot u (G.b e))
  have ha : A.Finite := (Set.finite_range _).union (Set.finite_range _)
  refine ((ha.prod (G.height_fin u)).image (fun p => p.1 - p.2)).subset ?_
  rintro _ (⟨e,rfl⟩|⟨e,rfl⟩)
  · exact ⟨(_, _),⟨Or.inl ⟨e.2.val,rfl⟩,⟨G.rows.l e,rfl⟩⟩,rfl⟩
  exact ⟨(_, _),⟨Or.inr ⟨e.2.val,rfl⟩,⟨G.rows.r e,rfl⟩⟩,rfl⟩

theorem dirEdge (e : G.Occ) : G.firing u 0 (G.rows.l e).val (G.rows.r e).val
    (G.enter u e) (G.leave u e - G.enter u e) (G.output e) := by
  have h := G.legal u 0 e.2.property
  simp only [score,src,dst,zero_mul,zero_add] at h
  exact h

theorem occurrence (x : ↥G.active) (y : Stock d) (v h o : ℝ)
    (r : G.firing u 0 x.val y v h o) :
    ∃ e : G.Occ, G.rows.l e = x ∧ (G.rows.r e).val = y ∧
      G.enter u e = v ∧ G.leave u e = v+h ∧ G.output e = o := by
  obtain ⟨i,w,ha,hb,rfl,rfl,rfl⟩ := r
  have le : G.a i ≤ x.val := by rw [ha]; exact fun j => Nat.le_add_right _ _
  let e : G.Occ := ⟨x,i,(G.enabled _ _).mpr le⟩
  refine ⟨e,rfl,?_,?_,?_,rfl⟩
  · change x.val - G.a i + G.b i = y
    rw [ha,hb,show G.a i+w-G.a i = w from funext fun j => Nat.add_sub_cancel_left _ _,add_comm]
  · simp [enter,e,score,src]
  simp [leave,e,score,src,dst]

theorem dir_law (e : G.Occ) :
    (G.ix u e ≤ 0 ∧ G.ox u e ≤ 0) ∨ (0 < G.ix u e ∧ G.ox u e = G.ix u e) := by
  obtain ⟨M,hm⟩ := (Set.finite_range (fun i => score u 0 (G.src i))).bddAbove
  have h := G.dirEdge u e
  obtain ⟨_,h1,h2⟩ := budget_transmission (R := G.firing u 0) (M := M)
    (fun _ _ _ _ _ r => hm (G.scores u 0 _ _ _ _ _ r)) h (G.back _ _ _ _ _ _ _ h)
    (by rw [G.active_eq _ _ le_rfl]; exact (G.rows.l e).property)
  unfold ix ox height
  rcases min_le_iff.mp h1 with t|t <;> rcases min_le_iff.mp h2 with s|s <;>
    first | exact Or.inl ⟨by linarith,by linarith⟩ |
      by_cases lt : G.enter u e ≤ bestBudget (G.firing u 0) (G.rows.l e).val
      · exact Or.inl ⟨by linarith,by linarith⟩
      · exact Or.inr ⟨by linarith,by linarith⟩

private theorem lifted (t : ℝ) (ht : 0 < t) (x : ↥G.active) (s w : ℝ)
    (hs : G.height u x + t ≤ s) {y : Point d}
    (p : ReflTransGen (budgetStep (G.firing u 0)) (x.val,s,w) y) :
    ∃ z : ↥G.active, z.val = y.1 ∧ G.height u z + t ≤ y.2.1 ∧
      G.Link (fun e => t ≤ G.ix u e) x z := by
  induction p with
  | refl => exact ⟨x,rfl,hs,.refl _⟩
  | @tail a b _ step ih =>
    obtain ⟨z,az,hz,n,o,path⟩ := ih
    obtain ⟨v,h,l,r,le,eq,_⟩ := step
    rw [← az] at r
    obtain ⟨e,src,dst,he,he',ho⟩ := G.occurrence u _ _ _ _ _ r
    have cut : t ≤ G.ix u e := by unfold ix; rw [src,he]; linarith
    have law := ((G.dir_law u e).resolve_left (fun H => by linarith [H.1])).2
    unfold ox ix at law
    rw [src,he,he'] at law
    exact ⟨G.rows.r e,dst,by linarith,_,_,path.tail e cut src⟩

private theorem lower_walk (t : ℝ) (ht : 0 < t) (x y : ↥G.active) (n o)
    (p : G.FastPath (fun e => t ≤ G.ix u e) x y n o) :
    ReflTransGen (budgetStep (G.firing u 0))
      (x.val,G.height u x+t,0) (y.val,G.height u y+t,o) := by
  induction p with
  | refl => exact .refl
  | tail _ e cut src ih =>
    subst_vars
    have law := ((G.dir_law u e).resolve_left (fun H => by linarith [H.1])).2
    unfold ox ix at law
    unfold ix at cut
    exact ih.tail ⟨_,_,_,G.dirEdge u e,by dsimp only; linarith,by dsimp only; linarith,rfl⟩

theorem available_cut (mass : ∀ e, ∑ i, G.a e i = ∑ i, G.b e i)
    (t : ℝ) (ht : 0 < t) :
    G.Cut (fun e => t ≤ G.ix u e) (G.height u) := by
  refine ⟨mass,G.height_fin u,?_,?_,?_⟩
  · intro e cut
    have law := ((G.dir_law u e).resolve_left (fun H => by linarith [H.1])).2
    unfold ox ix at law
    unfold ix at cut
    have r := G.back u 0 _ _ _ _ _ (G.dirEdge u e)
    obtain ⟨z,eq,_,link⟩ := G.lifted u t ht (G.rows.r e) _ _ (by linarith) r
    exact (show z = G.rows.l e from Subtype.ext eq) ▸ link
  · intro x n o p
    have h := G.lower_walk u t ht x x n o p
    exact fast_closed (G.firing u 0) (G.values u 0) (Set.finite_range _) (G.scores u 0)
      (G.lift u 0) (G.back u 0) x.val (by rw [G.active_eq _ _ le_rfl]; exact x.property)
      _ _ _ _ (lt_add_of_pos_right _ ht) h
  · intro e f he lab eh
    have same : G.ix u f = G.ix u e := by
      change dot u (G.a f.2.val) - G.height u f.1 = dot u (G.a e.2.val) - G.height u e.1
      rw [lab,eh]
    have hf := he.trans_eq same.symm
    have q := ((G.dir_law u e).resolve_left (fun H => by linarith [H.1])).2
    have r := ((G.dir_law u f).resolve_left (fun H => by linarith [H.1])).2
    rw [same,← q] at r
    unfold ox leave at r
    rw [lab] at r
    exact ⟨hf,by linarith⟩

end SharpTailsProofs.Pricing.Graph
