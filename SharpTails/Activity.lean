module

public import SharpTails.Scored

@[expose] public section

noncomputable section

namespace SharpTailsProofs.Pricing

open Finset Relation

namespace Graph

variable {d : ℕ} {E : Type} [Fintype E] (G : Graph d E) (z : Fin d → ℝ) (α : ℝ)

abbrev walk (x y : Stock d × ℝ) := ReflTransGen (outputStep G.edges G.a G.b G.i G.j) x y

theorem enabled (x : Stock d) (e : E) : e ∈ G.edges x ↔ G.a e ≤ x := by simp [edges]

theorem proj {x y : Point d} (p : ReflTransGen (budgetStep (G.firing z α)) x y) (w : ℝ) :
    G.walk (x.1,x.2.2+w) (y.1,y.2.2+w) := by
  induction p with
  | refl => exact .refl
  | @tail a b _ e ih =>
    obtain ⟨v,h,o,⟨i,r,ha,hb,_,_,ho⟩,_,_,eq⟩ := e
    have he : G.a i ≤ a.1 := by rw [ha]; exact fun j => Nat.le_add_right _ _
    refine ih.tail ⟨i,(G.enabled _ _).mpr he,he,?_,?_⟩
    · change b.1 = a.1 - G.a i + G.b i
      rw [hb,ha,show G.a i+r-G.a i = r from funext fun j => Nat.add_sub_cancel_left _ _,add_comm]
    · dsimp only
      linarith

theorem unproj {x y : Stock d × ℝ} (p : G.walk x y) :
    ∃ M : ℝ, ∀ u ≤ M, ReflTransGen (budgetStep (G.firing z α)) (x.1,u,x.2)
      (y.1,u+(dot z y.1-dot z x.1)+α*(y.2-x.2),y.2) := by
  induction p with
  | refl =>
    refine ⟨0,fun u _ => ?_⟩
    simp only [sub_self,mul_zero,add_zero]
    exact .refl
  | @tail a b _ e ih =>
    obtain ⟨i,_,le,eq,eq'⟩ := e
    obtain ⟨M,hM⟩ := ih
    let r := a.1 - G.a i
    have ha : a.1 = G.a i + r := (funext fun j => Nat.add_sub_of_le (le j)).symm
    have hb : b.1 = G.b i + r := eq.trans (add_comm _ _)
    let v := score z α (G.src i)
    refine ⟨min M (v-(dot z a.1-dot z x.1)-α*(a.2-x.2)),?_⟩
    intro u hu
    obtain ⟨h₁,h₂⟩ := le_min_iff.mp hu
    have h : G.firing z α a.1 b.1 v (score z α (G.dst i)-v) ((G.j i:ℝ)-G.i i) :=
      ⟨i,r,ha,hb,rfl,rfl,rfl⟩
    refine (hM u h₁).tail ⟨_,_,_,h,by dsimp only; linarith,?_,eq'⟩
    dsimp only
    rw [eq',hb,ha,dot_add,dot_add]
    simp only [v,score,src,dst]
    ring

theorem reverse {x y : Stock d × ℝ} (p : G.walk x y) (w : ℝ) :
    G.walk (y.1,y.2+w) (x.1,x.2+w) := by
  induction p with
  | refl => exact .refl
  | @tail a b _ e ih =>
    obtain ⟨i,_,le,eq,eq'⟩ := e
    have h : G.firing (fun _ => 0) 0 a.1 b.1 (score (fun _ => 0) 0 (G.src i))
        (score (fun _ => 0) 0 (G.dst i) - score (fun _ => 0) 0 (G.src i))
        ((G.j i:ℝ) - G.i i) :=
      ⟨i,a.1 - G.a i,(funext fun j => Nat.add_sub_of_le (le j)).symm,eq.trans (add_comm _ _),rfl,rfl,rfl⟩
    have rev := G.proj _ _ (G.back _ _ _ _ _ _ _ h) (a.2+w)
    simp only [zero_add] at rev
    rw [show b.2+w = ((G.j i:ℝ)-G.i i)+(a.2+w) by linarith]
    exact rev.trans ih

theorem active_eq (hn : 0 ≤ α) : activeStocks (G.firing z α) = G.active := by
  ext x
  constructor
  · rintro ⟨u,t,y,w,P,Q,he,_,neg⟩
    have p : G.walk (x,0) (y.1,y.2.2-t) := by
      simpa [sub_eq_add_neg] using G.proj _ _ P (-t)
    have q : G.walk (y.1,y.2.2-t) (y.1,w.2.2-t) := by
      simpa [he,sub_eq_add_neg] using G.proj _ _ Q (-t)
    have rev := G.reverse p (w.2.2-y.2.2)
    simp only [zero_add] at rev
    rw [show y.2.2 - t + (w.2.2-y.2.2) = w.2.2-t by ring] at rev
    exact ⟨_,sub_neg.mpr neg,(p.trans q).trans rev⟩
  rintro ⟨v,neg,p⟩
  obtain ⟨M,hM⟩ := G.unproj z α p
  refine ⟨M,0,_,_,.refl,hM M le_rfl,rfl,?_,neg⟩
  simpa using mul_nonpos_of_nonneg_of_nonpos hn neg.le

theorem stays {x y v h o} (e : G.firing z α x y v h o)
    (hx : x ∈ G.active) (hn : 0 ≤ α) : y ∈ G.active := by
  rw [← G.active_eq z α hn] at hx ⊢
  obtain ⟨M,hm⟩ := (Set.finite_range (fun i => score z α (G.src i))).bddAbove
  exact (budget_transmission (R := G.firing z α) (M := M)
    (fun a b u k l h => hm (G.scores _ _ _ _ _ _ _ h)) e (G.back z α _ _ _ _ _ e) hx).1

theorem legal {x : Stock d} {e : E} (he : e ∈ G.edges x) :
    G.firing z α x (x-G.a e+G.b e) (score z α (G.src e))
      (score z α (G.dst e)-score z α (G.src e)) ((G.j e:ℝ)-G.i e) :=
  ⟨e,x-G.a e,(funext fun j => Nat.add_sub_of_le (((G.enabled _ _).mp he) j)).symm,add_comm _ _,rfl,rfl,rfl⟩

theorem target {x : Stock d} {e : E} (hx : x ∈ G.active) (he : e ∈ G.edges x) :
    x - G.a e + G.b e ∈ G.active :=
  G.stays 0 0 (G.legal _ _ he) hx le_rfl

end Graph
end SharpTailsProofs.Pricing

