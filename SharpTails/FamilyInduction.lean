module

public import SharpTails.FamilyJoin
public import Mathlib.Data.Fintype.Card

@[expose] public section

noncomputable section

namespace SharpTailsProofs.Families
open Finset Real

theorem constructFamily (N : ℕ) : ∀ {ι : Type} [Fintype ι], Fintype.card ι = N →
    ∀ (a : ℝ) (E : (ι → ℝ) → ℝ), (∀ v, 0 < E v) → ∃ B, Ready a E B := by
  classical
  induction N with
  | zero =>
    intro ι inst h a E _he
    have empty := Fintype.card_eq_zero_iff.mp h
    let B : Bounds := ⟨∅,1,1,1,1,1,one_pos,one_pos,one_pos,one_pos⟩
    refine ⟨B, ?_⟩
    intro n X _
    refine ⟨fun _ c => c = 0, ⟨0,rfl⟩, ?_, ?_⟩
    · intro _ c hc
      refine ⟨fun i => isEmptyElim i, ?_⟩
      change c = 0 at hc
      rw [hc]
      exact ⟨le_rfl, mul_nonneg B.cap_pos.le (exp_pos _).le⟩
    · exact fun _ _ _ _ _ _ _ _ i => isEmptyElim i
  | succ n ih =>
    intro ι inst h a E he
    have ne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    let i := Classical.choice ne
    have hcard : Fintype.card (Rest i) = n := by
      change Fintype.card {j : ι // ¬ j = i} = n
      rw [Fintype.card_subtype_compl (fun j => j = i)]
      simp [h]
    have cen (t : ℝ) := constructCenter i t E he (fun e he' => ih hcard t e he')
    obtain ⟨B,hB⟩ := Classical.axiomOfChoice cen
    exact joinCenters E a B hB

abbrev Grid (d : Type) (B : Bounds) :=
  {z : d → ℝ // ∀ i, 0 ≤ z i ∧ Int.fract (z i) ∈ B.grid}

variable {d : Type} [Fintype d]

theorem grid_box (B : Bounds) :
    ∃ M : ℕ, ∀ v : d → ℝ, ∃ U : Finset (Grid d B), U.card ≤ M ∧
      ∀ z : Grid d B, (∀ i, v i - 1 < z.val i ∧ z.val i ≤ v i) → z ∈ U := by
  classical
  let encode (z : Grid d B) : d → B.grid := fun i => ⟨_, (z.property i).2⟩
  refine ⟨Fintype.card (d → B.grid), ?_⟩
  intro v
  let T := {z : Grid d B // ∀ i, v i - 1 < z.val i ∧ z.val i ≤ v i}
  have hinj : Function.Injective (fun z : T => encode z.val) := by
    intro x y he
    apply Subtype.ext
    apply Subtype.ext
    funext i
    have h : Int.fract (x.val.val i) = Int.fract (y.val.val i) :=
      congrArg Subtype.val (congrFun he i)
    have hx := Int.fract_add_floor (x.val.val i)
    have hy := Int.fract_add_floor (y.val.val i)
    obtain ⟨hx₁,hx₂⟩ := x.property i
    obtain ⟨hy₁,hy₂⟩ := y.property i
    have h1 : ⌊x.val.val i⌋ < ⌊y.val.val i⌋ + 1 := by
      have h' : (⌊x.val.val i⌋ : ℝ) < (⌊y.val.val i⌋ : ℝ) + 1 := by linarith
      exact_mod_cast h'
    have h2 : ⌊y.val.val i⌋ < ⌊x.val.val i⌋ + 1 := by
      have h' : (⌊y.val.val i⌋ : ℝ) < (⌊x.val.val i⌋ : ℝ) + 1 := by linarith
      exact_mod_cast h'
    rw [show ⌊x.val.val i⌋ = ⌊y.val.val i⌋ by omega] at hx
    linarith
  let _ : Fintype T := Fintype.ofInjective _ hinj
  refine ⟨univ.image (fun z : T => z.val), ?_, ?_⟩
  · exact card_image_le.trans ((card_univ).le.trans (Fintype.card_le_of_injective _ hinj))
  · exact fun z hz => mem_image.mpr ⟨⟨z,hz⟩,mem_univ _,rfl⟩


theorem minimize (B : Bounds) (Y : d → ℝ) (hy : ∀ i, 0 < Y i)
    (c : Grid d B → ℝ) (hc : ∀ z, 0 ≤ c z) (u : Grid d B) :
    let cost := fun z : Grid d B => c z + ∑ i, z.val i * Y i
    ∃ z, ∀ v, cost z ≤ cost v := by
  classical
  intro cost
  obtain ⟨M, box⟩ := grid_box (d := d) B
  obtain ⟨U, hU⟩ := Classical.axiomOfChoice box
  obtain ⟨A, hu⟩ := upperBound (fun i => cost u / Y i)
  obtain ⟨N, hn⟩ := exists_nat_gt A
  let T := (univ : Finset (d → Fin (N+1))).biUnion (fun v => U (fun t => (v t).val))
  have hT (z : Grid d B) (hz : cost z ≤ cost u) : z ∈ T := by
    have hceil (i : d) : ⌈z.val i⌉₊ ≤ N := by
      have hterm : z.val i * Y i ≤ ∑ t, z.val t * Y t :=
        single_le_sum (f := fun t => z.val t * Y t)
          (fun t _ => mul_nonneg (z.property t).1 (hy t).le) (mem_univ _)
      have hle : z.val i ≤ cost u / Y i :=
        (le_div_iff₀ (hy i)).mpr (hterm.trans ((le_add_of_nonneg_left (hc z)).trans hz))
      exact Nat.ceil_le.mpr ((hle.trans (hu i)).trans hn.le)
    let v (t : d) : Fin (N+1) := ⟨⌈z.val t⌉₊,Nat.lt_succ_of_le (hceil t)⟩
    refine mem_biUnion.mpr ⟨v, mem_univ _, (hU _).2 z ?_⟩
    intro t
    dsimp only [v]
    exact ⟨by linarith [Nat.ceil_lt_add_one (z.property t).1], Nat.le_ceil _⟩
  obtain ⟨z, _, h⟩ := exists_min_image T cost ⟨u,hT u le_rfl⟩
  refine ⟨z, ?_⟩
  intro v
  rcases le_total (cost v) (cost u) with hv|hv
  · exact h v (hT v hv)
  · exact (h u (hT u le_rfl)).trans hv

end SharpTailsProofs.Families
