module

public import SharpTails.Fast
public import SharpTails.CutScores

@[expose] public section

noncomputable section

namespace SharpTailsProofs.Pricing.Graph

open Finset Relation

variable {d : ℕ} {E : Type} [Fintype E] (G : Graph d E)


/- One common length and one common gap suffice for all cuts, including
the vacuous partition without any positive level. -/
theorem all_fast (u : Fin d → ℝ) (mass : ∀ e, ∑ i, G.a e i = ∑ i, G.b e i)
    (P : Partition (G.ix u)) :
    ∃ K : ℕ, ∀ {X : Type} (w : X → Fin d → ℝ), (∀ i, FewResidues (fun x => w x i)) →
      ∃ r : ℝ, 0 < r ∧ ∀ x L D, K ≤ L → 0 ≤ D →
        (∀ e : G.Occ, K *
          |score (w x) 1 (G.dst e.2.val) - score (w x) 1 (G.src e.2.val)| ≤ D) →
        ∀ i < P.m, Nonempty (G.Fast (fun e => i < P.k e) (w x) L r D) := by
  classical
  choose J hJ using fun i : Fin P.m => (G.partition_cut u mass P i.val i.isLt).fast
  let K := univ.sup J
  have jle : ∀ i, J i ≤ K := fun i => le_sup (f := J) (mem_univ i)
  refine ⟨K,?_⟩
  intro X w hw
  choose R hR data using fun i => hJ i w hw
  let T := insert (1:ℝ) (univ.image R)
  obtain ⟨r,hr,lo⟩ := exists_min_image T id ⟨1,mem_insert_self _ _⟩
  have rp : 0 < r := by
    rcases mem_insert.mp hr with e|h
    · rw [e]; exact zero_lt_one
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact hR i
  refine ⟨r,rp,?_⟩
  intro x L D le d0 small i hi
  let a : Fin P.m := ⟨i,hi⟩
  have rl : r ≤ R a := lo (R a) (mem_insert_of_mem (mem_image_of_mem R (mem_univ a)))
  refine data a x L r D ((jle a).trans le) rl d0 ?_
  intro e _
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast jle a) (abs_nonneg _)).trans (small e)

end SharpTailsProofs.Pricing.Graph
