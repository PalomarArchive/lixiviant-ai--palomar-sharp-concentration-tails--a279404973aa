module

public import SharpTails.Height

@[expose] public section

noncomputable section

namespace SharpTailsProofs

private abbrev Stock (d : ℕ) := Fin d → ℕ
private abbrev Rx (d : ℕ) := Stock d → Stock d → ℝ → ℝ → ℝ → Prop
private abbrev Pt (d : ℕ) := Stock d × ℝ × ℝ

private theorem slide {d : ℕ} {R : Rx d} {x y : Pt d}
    (p : Relation.ReflTransGen (budgetStep R) x y) (r s : ℝ) (hr : r ≤ 0) :
    Relation.ReflTransGen (budgetStep R)
      (x.1,x.2.1+r,x.2.2+s) (y.1,y.2.1+r,y.2.2+s) := by
  induction p with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨v,h,o,he,le,eq,eq'⟩ := e
    exact ih.tail ⟨v,h,o,he,by dsimp; linarith,by dsimp; linarith,by dsimp; linarith⟩

private theorem carry {d : ℕ} {R S : Rx d} {g : Stock d → ℝ} {M : ℝ}
    (cap : ∀ x y v h o, R x y v h o → v ≤ M)
    (back : ∀ x y v h o, R x y v h o →
      Relation.ReflTransGen (budgetStep R) (y,v+h,o) (x,v,0))
    (high : ∀ a z v h o, S a z v h o → a ∈ activeStocks R → g a < v →
      g z = g a+h ∧ ∃ u k, R a z u k o ∧ bestBudget R a < u)
    {x y : Pt d} (p : Relation.ReflTransGen (budgetStep S) x y)
    (hx : x.1 ∈ activeStocks R) (gt : g x.1 < x.2.1) :
    y.1 ∈ activeStocks R ∧ g y.1 < y.2.1 ∧
    ∃ m : ℝ, 0 < m ∧ ∀ t ≤ m,
      Relation.ReflTransGen (budgetStep R)
        (x.1,bestBudget R x.1+t,x.2.2) (y.1,bestBudget R y.1+t,y.2.2) ∧
      Relation.ReflTransGen (budgetStep R)
        (y.1,bestBudget R y.1+t,y.2.2) (x.1,bestBudget R x.1+t,x.2.2) := by
  induction p with
  | refl => exact ⟨hx,gt,1,one_pos,fun _ _ => ⟨.refl,.refl⟩⟩
  | @tail a z _ step ih =>
    obtain ⟨ha,ga,m,hm,go⟩ := ih
    obtain ⟨v,h,o,e,le,eq,eq'⟩ := step
    obtain ⟨ge,u,k,r,hu⟩ := high _ _ _ _ _ e ha (ga.trans_le le)
    have ret := back _ _ _ _ _ r
    obtain ⟨hz,h1,h2⟩ := budget_transmission cap r ret ha
    have he : bestBudget R z.1 = bestBudget R a.1 + k := by
      rw [min_eq_right (by linarith : bestBudget R a.1 + k ≤ u+k)] at h2
      rcases min_le_iff.mp h1 with h'|h' <;> linarith
    refine ⟨hz,by linarith,min m (u-bestBudget R a.1),lt_min hm (sub_pos.mpr hu),?_⟩
    intro t ht
    obtain ⟨f,b⟩ := go t (le_min_iff.mp ht).1
    have ht' : bestBudget R a.1+t ≤ u := by linarith [(le_min_iff.mp ht).2]
    refine ⟨f.tail ⟨u,k,o,r,ht',by dsimp; linarith,eq'⟩,?_⟩
    have rev := slide ret (bestBudget R a.1+t-u) a.2.2 (by linarith)
    simp only [zero_add] at rev
    rw [show u+k+(bestBudget R a.1+t-u) = bestBudget R z.1+t by linarith,
      show u+(bestBudget R a.1+t-u) = bestBudget R a.1+t by ring,
      show o+a.2.2 = z.2.2 by linarith] at rev
    exact rev.trans b

private theorem noGain {d : ℕ} {R : Rx d} {M : ℝ}
    (top : ∀ x ∈ activeStocks R, IsGreatest {p | escapeBudget R x p} (bestBudget R x))
    {x : Stock d} (hx : x ∈ activeStocks R) (hm : 0 < M) {u v : ℝ}
    (path : Relation.ReflTransGen (budgetStep R)
      (x,bestBudget R x+M,u) (x,bestBudget R x+M,v)) : u ≤ v := by
  by_contra! h
  have hh : escapeBudget R x (bestBudget R x+M) :=
    ⟨u,_,_,.refl,path,rfl,le_rfl,h⟩
  exact (not_le.mpr (lt_add_of_pos_right _ hm)) ((top x hx).2 hh)

/-- Every walk on strictly positive indices has zero output when it returns
to its initial stock. This includes all cuts at a positive index. -/
theorem fast_closed {d : ℕ}
    (R : (Fin d → ℕ) → (Fin d → ℕ) → ℝ → ℝ → ℝ → Prop)
    (V : Set ℝ) (hV : V.Finite)
    (scores : ∀ x y v h o, R x y v h o → v ∈ V)
    (lift : ∀ x y v h o, R x y v h o → ∀ r, R (x+r) (y+r) v h o)
    (back : ∀ x y v h o, R x y v h o →
      Relation.ReflTransGen (budgetStep R) (y,v+h,o) (x,v,0))
    (x : Fin d → ℕ) (hx : x ∈ activeStocks R) (p q u v : ℝ)
    (hp : bestBudget R x < p)
    (path : Relation.ReflTransGen (budgetStep R) (x,p,u) (x,q,v)) : v = u := by
  obtain ⟨M,hM⟩ := hV.bddAbove
  have cap : ∀ x y v h o, R x y v h o → v ≤ M :=
    fun x y v h o e => hM (scores x y v h o e)
  have high (a z t k o) (e : R a z t k o) (ha : a ∈ activeStocks R)
      (lt : bestBudget R a < t) :
      bestBudget R z = bestBudget R a+k ∧ ∃ u h, R a z u h o ∧ bestBudget R a < u := by
    refine ⟨?_,t,k,e,lt⟩
    obtain ⟨_,h1,h2⟩ := budget_transmission cap e (back _ _ _ _ _ e) ha
    rw [min_eq_right (by linarith : bestBudget R a+k ≤ t+k)] at h2
    rcases min_le_iff.mp h1 with h'|h' <;> linarith
  obtain ⟨_,_,m,hm,h⟩ := carry cap back high path hx hp
  have top := (active_records R V hV scores lift back).1
  exact le_antisymm (noGain top hx hm (h m le_rfl).2) (noGain top hx hm (h m le_rfl).1)

/-- Stability under change of direction. A feasible candidate is optimal
if each strictly positive index transmits the new height exactly and its
edge still has positive index at the old direction. -/
theorem stable_records {d : ℕ}
    (R : (Fin d → ℕ) → (Fin d → ℕ) → ℝ → ℝ → ℝ → Prop)
    (V : Set ℝ) (hV : V.Finite)
    (scores : ∀ x y v h o, R x y v h o → v ∈ V)
    (lift : ∀ x y v h o, R x y v h o → ∀ r, R (x+r) (y+r) v h o)
    (back : ∀ x y v h o, R x y v h o →
      Relation.ReflTransGen (budgetStep R) (y,v+h,o) (x,v,0))
    (S : (Fin d → ℕ) → (Fin d → ℕ) → ℝ → ℝ → ℝ → Prop) (g : (Fin d → ℕ) → ℝ)
    (high : ∀ a z v h o, S a z v h o → a ∈ activeStocks R → g a < v →
      g z = g a+h ∧ ∃ u k, R a z u k o ∧ bestBudget R a < u)
    (feas : ∀ x ∈ activeStocks R, escapeBudget S x (g x)) :
    ∀ x ∈ activeStocks R, IsGreatest {p | escapeBudget S x p} (g x) ∧
      bestBudget S x = g x := by
  obtain ⟨M,hM⟩ := hV.bddAbove
  have cap : ∀ x y v h o, R x y v h o → v ≤ M :=
    fun x y v h o e => hM (scores x y v h o e)
  have top := (active_records R V hV scores lift back).1
  intro x hx
  suffices h : IsGreatest {p | escapeBudget S x p} (g x) from ⟨h,h.csSup_eq⟩
  refine ⟨feas x hx,?_⟩
  intro p hp
  by_contra! h
  obtain ⟨w,u,z,P,Q,he,_,neg⟩ := hp
  obtain ⟨hu,gu,_⟩ := carry cap back high P hx h
  obtain ⟨_,_,m,hm,go⟩ := carry cap back high Q hu gu
  have loop := (go m le_rfl).1
  rw [he] at loop
  exact neg.not_ge (noGain top hu hm loop)

end SharpTailsProofs
