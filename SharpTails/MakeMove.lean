module

public import SharpTails.CutScores
public import SharpTails.Fast
public import SharpTails.Residual
public import SharpTails.IterSchedule

@[expose] public section

noncomputable section

namespace SharpTailsProofs.Pricing.Graph

open Finset

variable {d : ℕ} {E : Type} [Fintype E] (G : Graph d E)

def HasWords (a : Axis d) (b : ↥G.active → ℝ) (k : ℕ) : Prop :=
  ∀ (w : Fin d → ℝ) (C : ℝ), 0 ≤ C →
    (∀ e, |score w 1 (G.dst e) - score w 1 (G.src e)| ≤ C) →
    ∀ x : ↥G.active, ∃ (n c : ℕ) (p : ℕ → ↥G.active) (e : ℕ → G.Occ) (A W : ℕ → ℝ),
      n ≤ k ∧ c < n ∧ p 0 = x ∧ p n = p c ∧ A 0 = 0 ∧ W 0 = 0 ∧
      A n ≤ A c - 1 ∧ W n = W c ∧
      ∀ i < n, G.rows.l (e i) = p i ∧ G.rows.r (e i) = p (i+1) ∧
        A (i+1) = A i + (score w 1 (G.dst (e i).2.val)-score w 1 (G.src (e i).2.val)) ∧
        W (i+1) = W i + (G.leave a.dir (e i)-G.enter a.dir (e i)) ∧
        b x + W i ≤ G.enter a.dir (e i) ∧ A i ≤ (k:ℝ)*C

theorem build_move (u : Fin d → ℝ) (P : Partition (G.ix u)) (a : Axis d)
    (f : ℝ →ₗ[ℚ] ℝ) (dir : a.dir = f ∘ u)
    (L : Iter.Limits) (g : G.CutScores u P f L.δ₀) (unit : L.δ₀ ≤ 1)
    (cut : P.m ≤ L.L) (top : f (P.h P.m) ≤ L.J) (V : Finset ℝ) (card : V.card ≤ L.L)
    (cover : ∀ x, f (G.height u x) ∈ V) (bound : ∀ x, |f (G.height u x)| ≤ L.B)
    (k : ℕ) (hk : k ≤ L.L) (word : G.HasWords a (fun x => f (G.height u x)) k)
    (z : Price d) (T : ℕ) (C : ℝ) (hc : 0 ≤ C)
    (small : ∀ e, |score (remainderVec a z) 1 (G.src e)| ≤ C ∧
      |score (remainderVec a z) 1 (G.dst e)| ≤ C ∧
      |score (remainderVec a z) 1 (G.dst e) - score (remainderVec a z) 1 (G.src e)| ≤ C)
    (cost : ((k:ℝ)+1)*C ≤ L.δ₀*weight (reduce T z a)/1000)
    (all : ∀ i < P.m, Nonempty (G.Fast (fun e => i < P.k e) (remainderVec a z) L.L L.ρ
      (L.δ₀ * weight (reduce T z a) / 1000))) :
    Nonempty (Iter.Move G.rows (G.price z) (G.price (reduce T z a))
      (fun x => f (G.height u x)) L) := by
  classical
  let Q := fun i (h : i < P.m) => Classical.choice (all i h)
  let U := fun x i => if h : i < P.m then (Q i h).P x else 0
  let Y := fun x i => if h : i < P.m then (Q i h).Y x else x
  let move := fun i => if h : i < P.m then (Q i h).move else (fun _ _ => False)
  let size := fun i => if h : i < P.m then (Q i h).size else (fun _ => 0)
  refine ⟨⟨L.δ₀,le_rfl,unit,(reduce_weight T z a).trans_le (size_le T a z),V,cover,card,bound,
    G.enter a.dir,G.leave a.dir,(fun e => score (remainderVec a z) 1 (G.src e.2.val)),
    (fun e => score (remainderVec a z) 1 (G.dst e.2.val)),?_,?_,?_,?_,?_,?_,?_,
    P.m,cut,fun i => f (P.h i),P.k,?_,g.sep,top,P.bound,?_,U,Y,?_,?_,move,?_,size,?_,?_,?_⟩⟩
  · exact fun e => decompose_reduced a T z (G.src e.2.val)
  · exact fun e => decompose_reduced a T z (G.dst e.2.val)
  · exact fun e => decompose a z (G.src e.2.val)
  · exact fun e => decompose a z (G.dst e.2.val)
  · intro e
    unfold enter dot
    exact sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (show 0 ≤ a.dir i from a.unit.1 i)
  · intro e
    have h : C ≤ L.δ₀*weight (reduce T z a)/1000 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    exact ⟨(small e.2.val).1.trans h,(small e.2.val).2.1.trans h⟩
  · intro x
    obtain ⟨n,c,p,e,A,W,le,h1,h2,h3,h4,h5,h6,h7,h8⟩ :=
      word (remainderVec a z) C hc (fun i => (small i).2.2) x
    refine ⟨n,c,p,e,A,W,le.trans hk,h1,h2,h3,h4,h5,h6,h7,?_⟩
    intro i hi
    obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆⟩ := h8 i hi
    exact ⟨a₁,a₂,a₃,a₄,a₅,a₆.trans (show (k:ℝ)*C ≤ L.δ₀*weight (reduce T z a)/1000 by linarith)⟩
  · rw [P.zero,map_zero]
  · simpa only [dir] using g.indices
  · intro x i hi
    simpa only [U,dite_eq_left hi] using (Q i hi).nonneg x
  · intro e i hi
    have ht := hi.trans_le (P.bound e)
    simpa only [U,Y,dite_eq_left ht] using (Q i ht).exactFast e hi
  · intro i hi
    simp only [U,move,dite_eq_left hi]
    exact (Q i hi).word
  · intro i hi
    simp only [size,dite_eq_left hi]
    exact (Q i hi).sizePos
  · intro i hi
    simp only [U,Y,move,size,dite_eq_left hi]
    exact (Q i hi).down
  intro i hi
  simp only [U,Y,move,dite_eq_left hi]
  exact (Q i hi).flat

end SharpTailsProofs.Pricing.Graph
