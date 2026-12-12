module

public import SharpTails.IterAttainPath

@[expose] public section

noncomputable section

namespace SharpTailsProofs.Pricing
namespace Graph

open Real Finset

variable {d : ℕ} {E : Type} [Fintype E] (G : Graph d E)

private theorem graph_path {u : Fin d → ℝ} {x : Stock d} {b : ℝ}
    (t : G.Trace u x b) (y : ↥G.active) (r : Stock d) (hr : y.val = x+r) :
    ∃ (p : ℕ → ↥G.active) (e : ℕ → G.Occ), p 0 = y ∧ p t.n = p t.c ∧
      ∀ i < t.n, G.rows.l (e i) = p i ∧ G.rows.r (e i) = p (i+1) ∧ (e i).2.val = t.e i := by
  have active : ∀ i ≤ t.n, (t.q i).1+r ∈ G.active := by
    intro i hi
    induction i with
    | zero =>
      rw [t.start,← hr]
      exact y.property
    | succ i ih =>
      obtain ⟨s,hs,ht,_⟩ := t.step i hi
      exact G.stays 0 0
        (show G.firing 0 0 ((t.q i).1+r) ((t.q (i+1)).1+r)
          (score 0 0 (G.src (t.e i))) (score 0 0 (G.dst (t.e i))-score 0 0 (G.src (t.e i)))
          ((G.j (t.e i):ℝ)-G.i (t.e i)) from
          ⟨t.e i,s+r,by rw [hs,add_assoc],by rw [ht,add_assoc],rfl,rfl,rfl⟩)
        (ih (by omega)) le_rfl
  let p : ℕ → ↥G.active := fun i => if hi : i ≤ t.n then ⟨_,active i hi⟩ else y
  have hp : ∀ i ≤ t.n, (p i).val = (t.q i).1+r := fun i hi => by simp [p,hi]
  have occ : ∀ i : Fin t.n, ∃ e : G.Occ, G.rows.l e = p i ∧
      G.rows.r e = p (i.val+1) ∧ e.2.val = t.e i := by
    intro i
    obtain ⟨s,hs,ht,_⟩ := t.step i i.isLt
    have h : G.a (t.e i) ≤ (p i).val := by
      rw [hp _ i.isLt.le,hs,add_assoc]
      exact fun j => Nat.le_add_right _ _
    refine ⟨⟨p i,t.e i,(G.enabled _ _).mpr h⟩,rfl,Subtype.ext ?_,rfl⟩
    change (p i).val-G.a (t.e i)+G.b (t.e i) = (p (i.val+1)).val
    rw [hp _ i.isLt.le,hp _ i.isLt,hs,ht,add_assoc,add_assoc]
    rw [show G.a (t.e i)+(s+r)-G.a (t.e i) = s+r from
      funext fun _ => Nat.add_sub_cancel_left _ _,add_comm]
  choose e he using occ
  refine ⟨p,fun i => e (if h : i < t.n then ⟨i,h⟩ else ⟨t.c,t.hc⟩),Subtype.ext ?_,
    Subtype.ext ?_,?_⟩
  · rw [hp _ (Nat.zero_le _),t.start,hr]
  · rw [hp _ le_rfl,hp _ t.hc.le,t.closed]
  intro i h
  dsimp only
  rw [dite_eq_left h]
  exact he ⟨i,h⟩

def gapSet {u : Fin d → ℝ} {x : Stock d} {b : ℝ} (t : G.Trace u x b) : Set ℝ :=
  Set.range fun i : Fin t.n => dot u (G.a (t.e i))-(t.q i).2.1

theorem map_dot (f : ℝ →ₗ[ℚ] ℝ) (u : Fin d → ℝ) (x : Stock d) :
    f (dot u x) = dot (f ∘ u) x := by
  rw [dot,map_sum,dot]
  refine sum_congr rfl fun i _ => ?_
  simpa [nsmul_eq_mul] using map_nsmul f (x i) (u i)

theorem translated_trace {u : Fin d → ℝ} {x : Stock d} {b : ℝ}
    (t : G.Trace u x b) (L : ℕ) (hn : t.n ≤ L)
    (f : ℝ →ₗ[ℚ] ℝ) (hf : ∀ s ∈ G.gapSet t, 0 ≤ f s)
    (w : Fin d → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (scores : ∀ e : E, |score w 1 (G.dst e)-score w 1 (G.src e)| ≤ C)
    (y : ↥G.active) (r : Stock d) (hr : y.val = x+r) :
    ∃ (n c : ℕ) (p : ℕ → ↥G.active) (e : ℕ → G.Occ) (A W : ℕ → ℝ),
      n ≤ L ∧ c < n ∧ p 0 = y ∧ p n = p c ∧ A 0 = 0 ∧ W 0 = 0 ∧
      A n ≤ A c - 1 ∧ W n = W c ∧
      ∀ i < n, G.rows.l (e i) = p i ∧ G.rows.r (e i) = p (i+1) ∧
        A (i+1) = A i + (score w 1 (G.dst (e i).2.val)-score w 1 (G.src (e i).2.val)) ∧
        W (i+1) = W i + (dot (f ∘ u) (G.b (e i).2.val)-dot (f ∘ u) (G.a (e i).2.val)) ∧
        f b + W i ≤ dot (f ∘ u) (G.a (e i).2.val) ∧ A i ≤ L*C := by
  obtain ⟨p,e,hp,he,hq⟩ := G.graph_path t y r hr
  let A := fun i => dot w (t.q i).1 - dot w x + ((t.q i).2.2 - (t.q 0).2.2)
  let W := fun i => f (t.q i).2.1 - f b
  have ha : ∀ i < t.n, A (i+1) = A i +
      (score w 1 (G.dst (t.e i))-score w 1 (G.src (t.e i))) := by
    intro i hi
    obtain ⟨s,hx,hy,_,_,ho⟩ := t.step i hi
    unfold A
    rw [hx,hy,dot_add,dot_add,ho]
    simp only [score,src,dst]
    ring
  have hz : A 0 = 0 := by simp [A,t.start]
  have bound : ∀ i ≤ t.n, A i ≤ i*C := by
    intro i hi
    induction i with
    | zero => simp [hz]
    | succ i ih =>
      rw [ha i hi,Nat.cast_succ]
      linarith only [ih (Nat.le_of_lt hi),(abs_le.mp (scores (t.e i))).2]
  refine ⟨t.n,t.c,p,e,A,W,hn,t.hc,hp,he,hz,by simp [W,t.initial],?_,?_,?_⟩
  · unfold A
    rw [t.closed]
    linarith only [t.drop]
  · unfold W
    rw [t.balanced]
  intro i hi
  obtain ⟨hl,hr',he'⟩ := hq i hi
  refine ⟨hl,hr',?_⟩
  rw [he']
  refine ⟨ha i hi,?_,?_,(bound i hi.le).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hi.le.trans hn)) hc)⟩
  · obtain ⟨_,_,_,_,hw,_⟩ := t.step i hi
    unfold W
    rw [hw,map_add,map_sub,map_dot,map_dot]
    ring
  · have h := hf (dot u (G.a (t.e i))-(t.q i).2.1) ⟨⟨i,hi⟩,rfl⟩
    rw [map_sub,map_dot] at h
    unfold W
    linarith only [h]

end Graph
end SharpTailsProofs.Pricing
