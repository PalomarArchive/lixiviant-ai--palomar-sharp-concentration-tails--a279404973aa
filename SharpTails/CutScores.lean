module

public import SharpTails.Direction
public import SharpTails.RankCuts

@[expose] public section

noncomputable section

namespace SharpTailsProofs.Pricing

open Finset

theorem dot_map {d : ℕ} (u : Fin d → ℝ) (f : ℝ →ₗ[ℚ] ℝ) (x : Stock d) :
    dot (f ∘ u) x = f (dot u x) := by
  simp only [dot,Function.comp_apply,map_sum,← nsmul_eq_mul,map_nsmul]

private theorem separate (A : Set ℝ) (fin : A.Finite) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ t ∈ A, 0 < t → δ+δ ≤ t := by
  classical
  let B := insert 2 (fin.toFinset.filter (0 < ·))
  let m := B.min' ⟨2,mem_insert_self _ _⟩
  have hm : 0 < m := by
    have h : m ∈ B := min'_mem B _
    rcases mem_insert.mp h with e|e
    · rw [e]; norm_num
    exact (mem_filter.mp e).2
  have mb : m ≤ 2 := min'_le B _ (mem_insert_self _ _)
  refine ⟨m/2,by linarith,by linarith,?_⟩
  intro t ht pos
  have h : m ≤ t := min'_le B _ (mem_insert_of_mem
    (mem_filter.mpr ⟨fin.mem_toFinset.mpr ht,pos⟩))
  linarith

namespace Graph

variable {d : ℕ} {E : Type} [Fintype E] (G : Graph d E) (u : Fin d → ℝ)

theorem partition_cut (mass : ∀ e, ∑ i, G.a e i = ∑ i, G.b e i)
    (P : Partition (G.ix u)) (i) (hi : i < P.m) :
    G.Cut (fun e => i < P.k e) (G.height u) := by
  have e : (fun e => i < P.k e) = (fun e => P.h (i+1) ≤ G.ix u e) :=
    funext fun e => propext ((P.above i hi).2 e)
  rw [e]
  exact G.available_cut u mass _ (P.above i hi).1

structure CutScores (P : Partition (G.ix u)) (f : ℝ →ₗ[ℚ] ℝ) (δ : ℝ) : Prop where
  sep : ∀ i < P.m, f (P.h i) + δ ≤ f (P.h (i+1))
  indices : ∀ e, (G.enter (f ∘ u) e - f (G.height u (G.rows.l e)) = f (P.h (P.k e)) ∧
      G.leave (f ∘ u) e - f (G.height u (G.rows.r e)) = f (P.h (P.k e))) ∨
    (P.k e = 0 ∧
      (G.enter (f ∘ u) e - f (G.height u (G.rows.l e)) = 0 ∨
        G.enter (f ∘ u) e - f (G.height u (G.rows.l e)) ≤ -δ) ∧
      (G.leave (f ∘ u) e - f (G.height u (G.rows.r e)) = 0 ∨
        G.leave (f ∘ u) e - f (G.height u (G.rows.r e)) ≤ -δ))

theorem cut_stability (P : Partition (G.ix u)) :
    ∃ B : Set ℝ, B.Finite ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ f : ℝ →ₗ[ℚ] ℝ, (∀ t ∈ B, |f t - t| < δ) → G.CutScores u P f δ := by
  let J := Set.range (G.ix u) ∪ Set.range (G.ox u)
  let D := fun i => P.h (i+1) - P.h i
  let B := (D '' Set.Iio P.m) ∪ (Neg.neg '' J)
  have hb : B.Finite := ((Set.finite_Iio _).image _).union ((G.index_fin u).image _)
  obtain ⟨δ,hδ,hδ',low⟩ := separate B hb
  refine ⟨B,hb,δ,hδ,hδ',?_⟩
  intro f hf
  have pos (t) (ht : t ∈ B) (lt : 0 < t) : δ ≤ f t := by
    linarith [(abs_lt.mp (hf t ht)).1,low t ht lt]
  have neg (t) (ht : t ∈ J) (le : t ≤ 0) : f t = 0 ∨ f t ≤ -δ := by
    rcases le.eq_or_lt with h|h
    · simp [h]
    have e := pos _ (Or.inr (Set.mem_image_of_mem Neg.neg ht)) (neg_pos.mpr h)
    rw [map_neg] at e
    exact .inr (by linarith)
  constructor
  · intro i hi
    have e := pos (D i) (Or.inl (Set.mem_image_of_mem D hi)) (sub_pos.mpr (P.inc i hi))
    unfold D at e
    rw [map_sub] at e
    linarith
  intro e
  have h₁ : G.enter (f ∘ u) e - f (G.height u (G.rows.l e)) = f (G.ix u e) := by
    rw [ix,map_sub]; exact congrArg (· - f (G.height u (G.rows.l e))) (dot_map u f _)
  have h₂ : G.leave (f ∘ u) e - f (G.height u (G.rows.r e)) = f (G.ox u e) := by
    rw [ox,map_sub]; exact congrArg (· - f (G.height u (G.rows.r e))) (dot_map u f _)
  rw [h₁,h₂]
  rcases G.dir_law u e with ⟨a,b⟩|⟨a,b⟩
  · have he : P.k e = 0 := by
      by_contra! ne
      have h : 0 < P.m := (Nat.pos_of_ne_zero ne).trans_le (P.bound e)
      exact (a.not_gt ((P.above 0 h).1.trans_le
        (((P.above 0 h).2 e).mp (Nat.pos_of_ne_zero ne))))
    exact .inr ⟨he,neg _ (.inl ⟨e,rfl⟩) a,neg _ (.inr ⟨e,rfl⟩) b⟩
  simp [P.read,max_eq_left a.le,b]

end Graph
end SharpTailsProofs.Pricing
