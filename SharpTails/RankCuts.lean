module

public import SharpTails.Costs

@[expose] public section

noncomputable section

namespace SharpTailsProofs.Pricing

open Finset

structure Partition {I : Type} (p : I → ℝ) where
  m : ℕ
  k : I → ℕ
  h : ℕ → ℝ
  zero : h 0 = 0
  inc : ∀ i < m, h i < h (i+1)
  bound : ∀ e, k e ≤ m
  read : ∀ e, h (k e) = max (p e) 0
  above : ∀ i < m, 0 < h (i+1) ∧ ∀ e, i < k e ↔ h (i+1) ≤ p e

theorem partition_exists {I : Type} (p : I → ℝ) (fin : (Set.range p).Finite) :
    Nonempty (Partition p) := by
  classical
  let A := (fin.image (fun t => max t 0)).toFinset
  let T := insert 0 A
  have zero : 0 ∈ T := mem_insert_self _ _
  have lo (t) (ht : t ∈ T) : 0 ≤ t := by
    rcases mem_insert.mp ht with rfl|mem
    · exact le_rfl
    obtain ⟨s,_,rfl⟩ := (Set.Finite.mem_toFinset _).mp mem
    exact le_max_right _ _
  have hp (e : I) : max (p e) 0 ∈ T := mem_insert_of_mem
    ((Set.Finite.mem_toFinset _).mpr (Set.mem_image_of_mem _ (Set.mem_range_self e)))
  have card := card_pos.mpr (show T.Nonempty from ⟨0,zero⟩)
  let b := T.orderIsoOfFin rfl
  let m := T.card-1
  let c := fun i => (⟨min i m,by unfold m; omega⟩ : Fin T.card)
  let h := fun i => (b (c i)).val
  have exactH (x : ↥T) : h (b.symm x).val = x.val := by
    have eq : c (b.symm x).val = b.symm x :=
      Fin.ext (min_eq_left (by unfold m; have := (b.symm x).isLt; omega))
    simp [h,eq]
  have strict (i j) (le : i ≤ m) (le' : j ≤ m) : h i < h j ↔ i < j := by
    change b (c i) < b (c j) ↔ _
    rw [b.lt_iff_lt]
    change min i m < min j m ↔ _
    rw [min_eq_left le,min_eq_left le']
  have hz : h 0 = 0 := by
    refine le_antisymm ?_ (lo _ (b (c 0)).property)
    have hmin : c 0 ≤ b.symm ⟨0,zero⟩ := Fin.mk_le_mk.mpr (by simp)
    exact (show (b (c 0)).val ≤ (b (b.symm ⟨0,zero⟩)).val from b.monotone hmin).trans_eq
      (by simp)
  let k := fun e => (b.symm ⟨_,hp e⟩).val
  have hk (e) : k e ≤ m := Nat.le_sub_one_of_lt (b.symm ⟨_,hp e⟩).isLt
  have read (e) : h (k e) = max (p e) 0 := exactH ⟨_,hp e⟩
  refine ⟨⟨m,k,h,hz,fun i hi => (strict _ _ hi.le hi).mpr (Nat.lt_succ_self _),hk,read,?_⟩⟩
  intro i hi
  have gt : 0 < h (i+1) := hz ▸ (strict 0 (i+1) (Nat.zero_le _) hi).mpr (Nat.succ_pos i)
  refine ⟨gt,fun e => ?_⟩
  have eq := not_congr (strict (k e) (i+1) (hk e) hi)
  rw [read,not_lt,not_lt,le_max_iff,or_iff_left gt.not_ge] at eq
  exact eq.symm

end SharpTailsProofs.Pricing
