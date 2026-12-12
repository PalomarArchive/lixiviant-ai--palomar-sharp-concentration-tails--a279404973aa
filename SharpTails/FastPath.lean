module

public import SharpTails.PriceRows
public import SharpTails.Moves
public import SharpTails.Residues
public import Mathlib.Order.Interval.Finset.Basic

@[expose] public section

noncomputable section

namespace SharpTailsProofs.Pricing.Graph

open Finset Relation

variable {d : ℕ} {E : Type} [Fintype E] (G : Graph d E)

def output (e : G.Occ) := (G.j e.2.val:ℝ) - G.i e.2.val

inductive FastPath (H : G.Occ → Prop) (x : ↥G.active) : ↥G.active → ℕ → ℝ → Prop
  | refl : FastPath H x x 0 0
  | tail {y : ↥G.active} {n : ℕ} {o : ℝ} (p : FastPath H x y n o)
      (e : G.Occ) (he : H e) (src : G.rows.l e = y) :
      FastPath H x (G.rows.r e) (n+1) (o + G.output e)

def Link (H : G.Occ → Prop) (x y : ↥G.active) := ∃ n o, G.FastPath H x y n o

structure Cut (H : G.Occ → Prop) (b : ↥G.active → ℝ) : Prop where
  mass : ∀ e, ∑ i, G.a e i = ∑ i, G.b e i
  colors : (Set.range b).Finite
  back : ∀ e, H e → G.Link H (G.rows.r e) (G.rows.l e)
  zero : ∀ x n o, G.FastPath H x x n o → o = 0
  lift : ∀ e f : G.Occ, H e → f.2.val = e.2.val → b f.1 = b e.1 →
    H f ∧ b (G.rows.r f) = b (G.rows.r e)

variable {G} {H : G.Occ → Prop} {b : ↥G.active → ℝ}
  {x y z : ↥G.active} {n m : ℕ} {o t : ℝ}

theorem FastPath.trans (p : G.FastPath H x y n o) (q : G.FastPath H y z m t) :
    G.FastPath H x z (n+m) (o+t) := by
  induction q with
  | refl => simpa
  | tail _ e he src ih =>
    rw [← add_assoc, ← add_assoc]
    exact ih.tail e he src

theorem Link.refl (x : ↥G.active) : G.Link H x x := ⟨_,_,.refl⟩

theorem Link.trans (p : G.Link H x y) (q : G.Link H y z) : G.Link H x z := by
  obtain ⟨_,_,a⟩ := p
  obtain ⟨_,_,c⟩ := q
  exact ⟨_,_,a.trans c⟩

theorem Link.symm (p : G.Link H x y) (C : G.Cut H b) : G.Link H y x := by
  obtain ⟨n,o,p⟩ := p
  induction p with
  | refl => exact .refl _
  | tail _ e he src ih => exact (C.back e he).trans (src.symm ▸ ih)

theorem FastPath.shift (p : G.FastPath H x y n o) (C : G.Cut H b) (r : Stock d)
    (a : z.val = x.val + r) (c : b z = b x) :
    ∃ u : ↥G.active, u.val = y.val + r ∧ b u = b y ∧ G.FastPath H z u n o := by
  induction p with
  | refl => exact ⟨_,a,c,.refl⟩
  | @tail y n o _ e he src ih =>
    subst y
    obtain ⟨v,hv,hb,p⟩ := ih
    change v.val = e.1.val + r at hv
    have le := (G.enabled _ _).mp e.2.property
    have lev : G.a e.2.val ≤ v.val := by rw [hv]; exact le.trans fun i => Nat.le_add_right _ _
    let f : G.Occ := ⟨v,e.2.val,(G.enabled _ _).mpr lev⟩
    obtain ⟨hf,eq⟩ := C.lift e f he rfl hb
    refine ⟨_,?_,eq,p.tail f hf rfl⟩
    change v.val - G.a e.2.val + G.b e.2.val = e.1.val - G.a e.2.val + G.b e.2.val + r
    rw [hv]
    funext i
    simp only [Pi.add_apply,Pi.sub_apply]
    have hle : G.a e.2.val i ≤ e.1.val i := le i
    omega

theorem FastPath.mass (p : G.FastPath H x y n o) (C : G.Cut H b) :
    ∑ i, y.val i = ∑ i, x.val i := by
  induction p with
  | refl => rfl
  | tail _ e _ src ih =>
    rw [← src] at ih
    rw [← ih]
    change ∑ i, (e.1.val - G.a e.2.val + G.b e.2.val) i = ∑ i, e.1.val i
    simp only [Pi.add_apply,sum_add_distrib]
    rw [← C.mass,← sum_add_distrib]
    exact sum_congr rfl fun i _ => Nat.sub_add_cancel ((G.enabled _ _).mp e.2.property i)

theorem FastPath.unique (p : G.FastPath H x y n o) (q : G.FastPath H x y m t)
    (C : G.Cut H b) : o = t := by
  obtain ⟨_,_,r⟩ := Link.symm ⟨_,_,p⟩ C
  linarith [C.zero _ _ _ (p.trans r),C.zero _ _ _ (q.trans r)]

theorem Link.finite (C : G.Cut H b) (x : ↥G.active) :
    {y | G.Link H x y}.Finite := by
  let N := ∑ i, x.val i
  refine ((Set.finite_range (fun h : Fin d → Fin (N+1) => fun i => (h i).val)).preimage
    ((show Function.Injective (fun x : ↥G.active => x.val) from Subtype.val_injective).injOn)).subset ?_
  rintro y ⟨n,o,p⟩
  refine ⟨fun i => ⟨y.val i,Nat.lt_succ_of_le ?_⟩,rfl⟩
  exact (single_le_sum (f := y.val) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
    (p.mass C).le

end SharpTailsProofs.Pricing.Graph
