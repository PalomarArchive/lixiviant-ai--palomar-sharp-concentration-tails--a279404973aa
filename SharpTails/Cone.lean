module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Basic.Real.Basic

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset Module

/-- Section 5.3. A finite sequence, independent of the cutoff parameter t,
suffices under a local open cone hypothesis. The allowed subspaces P can
be restricted to rational spaces. The ray can be normalized arbitrarily
on states already below the cutoff. A moving map must preserve each
incident space and hit a wall missing the center if still above cutoff. -/
theorem cone_descent {V X I T : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [TopologicalSpace V]
    (P : Submodule ℝ V → Prop) (whole : P ⊤)
    (K : Set V) (compact : ∀ U, P U → IsCompact (K ∩ (U : Set V)))
    (ray : X → V) (small : T → X → Prop)
    (unit : ∀ t x, ¬small t x → ray x ∈ K)
    (step : T → X → I → X) (center : I → V) (cone : I → Set V)
    (walls : I → Finset (Submodule ℝ V))
    (opened : ∀ i, IsOpen (cone i))
    (cut : ∀ i W, W ∈ walls i → center i ∉ W ∧ ∀ U, P U → P (U ⊓ W))
    (cover : ∀ F : Finset (Submodule ℝ V), (∀ U ∈ F, P U) →
      ∀ v ∈ K, (∃ U ∈ F, v ∈ U) → ∃ i, v ∈ cone i ∧
        ∀ U ∈ F, ∀ y ∈ K, y ∈ U → y ∈ cone i → center i ∈ U)
    (fix : ∀ t x i, small t x → small t (step t x i))
    (outside : ∀ t x i, ray x ∉ cone i → step t x i = x)
    (move : ∀ t x i, ray x ∈ cone i → ¬small t (step t x i) →
      (∃ W ∈ walls i, ray (step t x i) ∈ W) ∧
      ∀ U, P U → ray x ∈ U → center i ∈ U → ray (step t x i) ∈ U) :
    ∃ L : List I, ∀ t x, small t (L.foldl (step t) x) := by
  classical
  have solve (n : ℕ) (F : Finset (Submodule ℝ V))
      (ok : ∀ U ∈ F, P U) (dim : ∀ U ∈ F, finrank ℝ U < n) :
      ∃ L : List I, ∀ t x, (small t x ∨ ∃ U ∈ F, ray x ∈ U) →
        small t (L.foldl (step t) x) := by
    induction n generalizing F with
    | zero =>
      refine ⟨[],?_⟩
      rintro t x (h|⟨U,hU,_⟩)
      · exact h
      exact (Nat.not_lt_zero _ (dim U hU)).elim
    | succ n ih =>
      let J := {i : I // ∀ U ∈ F, ∀ y ∈ K, y ∈ U → y ∈ cone i → center i ∈ U}
      let A := ⋃ U ∈ F, K ∩ (U : Set V)
      have ca : IsCompact A := F.finite_toSet.isCompact_biUnion (fun U h => compact U (ok U h))
      have inc : A ⊆ ⋃ i : J, cone i.val := by
        intro y hy
        obtain ⟨U,hU,hk,hu⟩ := Set.mem_iUnion₂.mp hy
        obtain ⟨i,hi,h⟩ := cover F ok y hk ⟨U,hU,hu⟩
        exact Set.mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩
      obtain ⟨B,hB⟩ := ca.elim_finite_subcover (fun i : J => cone i.val)
        (fun i => opened _) inc
      let D := F.biUnion fun U => B.biUnion fun i =>
        if center i.val ∈ U then (walls i.val).image (fun W => U ⊓ W) else ∅
      have member (Z) : Z ∈ D ↔ ∃ U ∈ F, ∃ i ∈ B, center i.val ∈ U ∧
          ∃ W ∈ walls i.val, U ⊓ W = Z := by
        have aux (p : Prop) [Decidable p] (s : Finset (Submodule ℝ V)) :
            Z ∈ (if p then s else ∅) ↔ p ∧ Z ∈ s := by by_cases h : p <;> simp [h]
        simp [D,aux]
      have good (Z) (h : Z ∈ D) : P Z ∧ finrank ℝ Z < n := by
        obtain ⟨U,hu,i,_,hc,W,hw,rfl⟩ := (member Z).mp h
        obtain ⟨miss,hp⟩ := cut _ _ hw
        have lt : U ⊓ W < U := lt_of_le_not_ge inf_le_left (fun hle => miss (hle hc).2)
        exact ⟨hp U (ok U hu),Nat.lt_of_lt_of_le
          (Submodule.finrank_lt_finrank_of_lt lt) (Nat.le_of_lt_succ (dim U hu))⟩
      obtain ⟨tail,ht⟩ := ih D (fun Z h => (good Z h).1) (fun Z h => (good Z h).2)
      refine ⟨B.toList.map Subtype.val ++ tail,?_⟩
      intro t x hx
      rw [List.foldl_append]
      apply ht
      by_cases sm : small t ((B.toList.map Subtype.val).foldl (step t) x)
      · exact Or.inl sm
      right
      have aux (L : List J) (hl : ∀ i ∈ L, i ∈ B) :
          let z := (L.map Subtype.val).foldl (step t) x
          ¬small t z → (∃ U ∈ F, ray z ∈ U) ∧
            ((∃ Z ∈ D, ray z ∈ Z) ∨ (z=x ∧ ∀ i ∈ L, ray x ∉ cone i.val)) := by
        induction L using List.reverseRecOn with
        | nil =>
          intro z h
          exact ⟨hx.resolve_left h,.inr ⟨rfl,by simp⟩⟩
        | append_singleton L i ih =>
          simp only [List.map_append,List.map_singleton,List.foldl_append,List.foldl_cons,
            List.foldl_nil]
          let y := (L.map Subtype.val).foldl (step t) x
          intro h
          have ns : ¬small t y := fun sy => h (fix _ _ _ sy)
          obtain ⟨⟨U,hu,hy⟩,earlier⟩ := ih (fun j hj => hl j (by simp [hj])) ns
          by_cases mov : ray y ∈ cone i.val
          · obtain ⟨⟨W,hw,hw'⟩,st⟩ := move t y _ mov h
            have hc := i.property U hu (ray y) (unit t y ns) hy mov
            have q := st U (ok U hu) hy hc
            exact ⟨⟨U,hu,q⟩,.inl ⟨U ⊓ W,(member _).mpr
              ⟨U,hu,i,hl _ (by simp),hc,W,hw,rfl⟩,q,hw'⟩⟩
          rw [outside t y _ mov]
          refine ⟨⟨U,hu,hy⟩,earlier.imp_right ?_⟩
          rintro ⟨e,no⟩
          refine ⟨e,?_⟩
          intro j hj
          rcases List.mem_append.mp hj with hj|hj
          · exact no j hj
          obtain rfl := List.mem_singleton.mp hj
          rw [← e]
          exact mov
      obtain ⟨⟨U,hU,hy⟩,done|⟨e,no⟩⟩ := aux B.toList (by simp) sm
      · exact done
      rw [e] at hy sm
      obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp (hB (Set.mem_iUnion₂.mpr ⟨U,hU,unit _ _ sm,hy⟩))
      exact (no i (mem_toList.mpr hi) h).elim
  obtain ⟨L,hL⟩ := solve (finrank ℝ (⊤ : Submodule ℝ V) + 1) {⊤}
    (by simpa) (by simp)
  exact ⟨L,fun t x => hL t x (.inr ⟨⊤,by simp,by simp⟩)⟩

end SharpTailsProofs
