module

public import SharpTails.PriceRows

@[expose] public section

noncomputable section

namespace SharpTailsProofs.Pricing

open Finset Relation

namespace Graph

variable {d : ℕ} {E : Type} [Fintype E] (G : Graph d E)

theorem uniform_unproj (T : ℕ) {x y : Stock d × ℝ} (p : G.walk x y) :
    ∃ M : ℝ, ∀ (z : Price d), weight z ≤ T → ∀ u ≤ M, ReflTransGen (budgetStep (G.firing z.val 1)) (x.1,u,x.2)
      (y.1,u+(dot z.val y.1-dot z.val x.1)+(y.2-x.2),y.2) := by
  induction p with
  | refl =>
    refine ⟨0,fun z _ u _ => ?_⟩
    simp only [sub_self,add_zero]
    exact .refl
  | @tail a b _ e ih =>
    obtain ⟨i,_,le,eq,eq'⟩ := e
    obtain ⟨M,hM⟩ := ih
    let r := a.1 - G.a i
    have ha : a.1 = G.a i + r := (funext fun j => Nat.add_sub_of_le (le j)).symm
    have hb : b.1 = G.b i + r := eq.trans (add_comm _ _)
    refine ⟨min M (-dot (fun _ => T) a.1-(a.2-x.2)),?_⟩
    intro z hz u hu
    let v := score z.val 1 (G.src i)
    obtain ⟨h₁,h₂⟩ := le_min_iff.mp hu
    have h : G.firing z.val 1 a.1 b.1 v (score z.val 1 (G.dst i)-v) ((G.j i:ℝ)-G.i i) :=
      ⟨i,r,ha,hb,rfl,rfl,rfl⟩
    have lo (q : Stock d) : 0 ≤ dot z.val q := sum_nonneg fun j _ =>
      mul_nonneg (by positivity) (z.property j)
    have hi : dot z.val a.1 ≤ dot (fun _ => T) a.1 :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        ((single_le_sum (f := z.val) (fun k _ => z.property k) (mem_univ j)).trans hz)
        (by positivity)
    have hv : 0 ≤ v := add_nonneg (by positivity) (lo _)
    refine (hM z hz u h₁).tail ⟨_,_,_,h,by dsimp only; linarith [lo x.1],?_,eq'⟩
    dsimp only
    rw [eq',hb,ha,dot_add,dot_add]
    simp only [v,score,src,dst]
    ring

theorem terminal_uniform (T : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε ≤ η → ∀ z : Price d, weight z ≤ T →
      Nonempty (Iter.Terminal G.rows (G.price z) ε) := by
  classical
  obtain ⟨B,hB,hA,cov⟩ := basis_below (fun x => x ∈ G.active)
  have lower (x : ↥B) : ∃ m : ℝ, ∀ z : Price d, weight z ≤ T →
      escapeBudget (G.firing z.val 1) x.val m := by
    obtain ⟨v,hv,p⟩ := hA _ x.property
    obtain ⟨m,hm⟩ := G.uniform_unproj T p
    refine ⟨m,fun z hz => ⟨0,_,_,.refl,hm z hz m le_rfl,rfl,?_,hv⟩⟩
    simpa using hv.le
  choose m hm using lower
  let _ := hB.fintype
  obtain ⟨l,hl⟩ := (Set.finite_range m).bddBelow
  obtain ⟨u,hu⟩ := (Set.finite_range (fun i => score (fun _ => T) 1 (G.src i))).bddAbove
  let A := 1+|l|+|u|
  have pos : 0 < A := by unfold A; positivity
  refine ⟨1/A,by positivity,?_⟩
  intro ε he hb z hz
  have cap (i) : score z.val 1 (G.src i) ≤ u := by
    refine le_trans ?_ (hu (Set.mem_range_self i))
    apply add_le_add le_rfl
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      ((single_le_sum (f := z.val) (fun k _ => z.property k) (mem_univ j)).trans hz)
      (by positivity)
  obtain ⟨top,_,_,mono,_⟩ := active_records _ _ (Set.finite_range _) (G.scores z.val 1)
    (G.lift z.val 1) (G.back z.val 1)
  apply G.terminal
  intro x hx
  obtain ⟨y,hy,hxy⟩ := cov x (by rw [← G.active_eq z.val 1 zero_le_one]; exact hx)
  have ya : y ∈ activeStocks (G.firing z.val 1) := ⟨_,hm ⟨y,hy⟩ z hz⟩
  have h1 : l ≤ bestBudget (G.firing z.val 1) x :=
    ((hl (Set.mem_range_self (⟨y,hy⟩ : ↥B))).trans ((top y ya).2 (hm ⟨y,hy⟩ z hz))).trans
      (mono ya hx hxy)
  have h2 : bestBudget (G.firing z.val 1) x ≤ u := by
    obtain ⟨w,v,a,p,q,_,_,neg⟩ := (top x hx).1
    by_contra! bad
    have no {b} (r : ReflTransGen (budgetStep (G.firing z.val 1))
        (x,bestBudget (G.firing z.val 1) x,w) b) :
        b = (x,bestBudget (G.firing z.val 1) x,w) := by
      induction r with
      | refl => rfl
      | tail _ e ih =>
        obtain ⟨_,_,_,⟨i,_,_,_,rfl,_⟩,le,_⟩ := e
        rw [ih] at le
        exact (bad.not_ge (le.trans (cap i))).elim
    rw [no p,no (p.trans q)] at neg
    exact (lt_irrefl _ neg).elim
  have h : |bestBudget (G.firing z.val 1) x| ≤ A := by
    unfold A
    exact abs_le.mpr ⟨by linarith [neg_le_abs l,abs_nonneg u],
      by linarith [le_abs_self u,abs_nonneg l]⟩
  exact (mul_le_mul_of_nonneg_left h he.le).trans ((le_div_iff₀ pos).mp hb)

end Graph
end SharpTailsProofs.Pricing

