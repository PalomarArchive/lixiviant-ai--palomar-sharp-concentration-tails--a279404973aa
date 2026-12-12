module

public import SharpTails.FastHeight
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

noncomputable section

namespace SharpTailsProofs.Pricing.Graph

open Finset Relation

variable {d : ℕ} {E : Type} [Fintype E] (G : Graph d E)


variable {X : Type}

theorem dot_residues (w : X → Fin d → ℝ) (hw : ∀ i, FewResidues (fun x => w x i))
    (a : Stock d) : FewResidues (fun x => dot (w x) a) := by
  apply FewResidues.total (u := fun x i => (a i:ℝ)*w x i)
  intro i
  simpa only [Rat.cast_natCast,mul_comm] using (hw i).scale (a i)

theorem gap_table {I : Type} [Fintype I] (f : I → X → ℝ) (h : ∀ i, FewResidues (f i)) :
    ∃ r : ℝ, 0 < r ∧ ∀ (x : X) (L : ℕ), Fintype.card I ≤ L →
      ∃ size : Fin L → ℝ, (∀ j, r ≤ size j) ∧ ∀ i, 0 < f i x → ∃ j, f i x = size j := by
  classical
  let g := fun i x => if 0 < f i x ∧ f i x ≤ 1 then f i x else 1
  have pos : ∀ i x, 0 < g i x ∧ g i x ≤ 1 := by
    intro i x
    unfold g
    split
    · assumption
    · exact ⟨zero_lt_one,le_rfl⟩
  have fin : ∀ i, (Set.range (g i)).Finite := by
    intro i
    exact ((h i).either (.const 1) (g i) (by intro x; unfold g; split <;> simp)).bounded
      (B := 1) fun x => ⟨(pos i x).1.le,(pos i x).2⟩
  have T := (Set.finite_iUnion fin).insert (1:ℝ)
  obtain ⟨r,hr,hm⟩ := exists_min_image T.toFinset id ⟨1,T.mem_toFinset.mpr (Set.mem_insert _ _)⟩
  have rp : 0 < r := by
    rcases Set.mem_insert_iff.mp (T.mem_toFinset.mp hr) with eq|m
    · rw [eq]; exact zero_lt_one
    obtain ⟨i,x,rfl⟩ := Set.mem_iUnion.mp m
    exact (pos i x).1
  refine ⟨r,rp,?_⟩
  intro x L le
  let e := Fintype.equivFin I
  let size := fun j : Fin L => if h : j.val < Fintype.card I then
    max r (f (e.symm ⟨j.val,h⟩) x) else r
  refine ⟨size,fun j => by unfold size; split; exact le_max_left _ _; exact le_rfl,?_⟩
  intro i hi
  have lower : r ≤ g i x :=
    hm _ (T.mem_toFinset.mpr (Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i,x,rfl⟩)))
  have rf : r ≤ f i x := lower.trans (by unfold g; split <;> grind)
  refine ⟨⟨(e i).val,(e i).isLt.trans_le le⟩,?_⟩
  simp [size,(e i).isLt,max_eq_right rf]

end SharpTailsProofs.Pricing.Graph
