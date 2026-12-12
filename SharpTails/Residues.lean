module

public import SharpTails.Geometry
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Fintype.Pi

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset

def FewResidues {X : Type} (f : X → ℝ) : Prop :=
  ∃ S : Set ℝ, S.Finite ∧ ∀ x, ∃ r ∈ S, ∃ k : ℤ, f x = r + k

namespace FewResidues

variable {X : Type} {f g : X → ℝ}

theorem const (r : ℝ) : FewResidues (fun _ : X => r) :=
  ⟨{r},Set.finite_singleton _,fun _ => ⟨r,rfl,0,by simp⟩⟩

theorem add (hf : FewResidues f) (hg : FewResidues g) :
    FewResidues (fun x => f x + g x) := by
  obtain ⟨S,hS,a⟩ := hf
  obtain ⟨T,hT,b⟩ := hg
  refine ⟨_,(hS.prod hT).image (fun p => p.1+p.2),?_⟩
  intro x
  obtain ⟨s,hs,k,eq⟩ := a x
  obtain ⟨t,ht,l,eq'⟩ := b x
  exact ⟨s+t,⟨(s,t),⟨hs,ht⟩,rfl⟩,k+l,by dsimp; rw [eq,eq',Int.cast_add]; ring⟩

theorem neg (hf : FewResidues f) : FewResidues (fun x => -f x) := by
  obtain ⟨S,hS,a⟩ := hf
  refine ⟨_,hS.image Neg.neg,?_⟩
  intro x
  obtain ⟨s,hs,k,eq⟩ := a x
  exact ⟨-s,⟨s,hs,rfl⟩,-k,by simp [eq,add_comm]⟩

theorem sub (hf : FewResidues f) (hg : FewResidues g) :
    FewResidues (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem either (hf : FewResidues f) (hg : FewResidues g) (h : X → ℝ)
    (e : ∀ x, h x = f x ∨ h x = g x) : FewResidues h := by
  obtain ⟨S,hS,a⟩ := hf
  obtain ⟨T,hT,b⟩ := hg
  refine ⟨S ∪ T,hS.union hT,?_⟩
  intro x
  rcases e x with eq|eq
  · obtain ⟨s,hs,k,he⟩ := a x
    exact ⟨s,Or.inl hs,k,eq.trans he⟩
  obtain ⟨t,ht,l,he⟩ := b x
  exact ⟨t,Or.inr ht,l,eq.trans he⟩

theorem absVal (hf : FewResidues f) : FewResidues (fun x => |f x|) :=
  hf.either hf.neg _ fun x => abs_choice (f x)

theorem scale (hf : FewResidues f) (q : ℚ) : FewResidues (fun x => f x * q) := by
  obtain ⟨S,hS,a⟩ := hf
  let Q := (q.den : ℤ)
  have hQ : 0 < Q := by unfold Q; exact_mod_cast q.den_pos
  let T := Set.Ico (0:ℤ) Q
  refine ⟨_,(hS.prod (show T.Finite from Set.finite_Ico _ _)).image
    (fun p => (p.1+(p.2:ℝ))*q),?_⟩
  intro x
  obtain ⟨s,hs,k,he⟩ := a x
  refine ⟨(s+↑(k%Q))*q,⟨(s,k%Q),⟨hs,Int.emod_nonneg k hQ.ne',Int.emod_lt_of_pos k hQ⟩,rfl⟩,
    k/Q*q.num,?_⟩
  have e : ((k%Q:ℤ):ℝ) + Q * ((k/Q:ℤ):ℝ) = (k:ℝ) := by
    exact_mod_cast Int.emod_add_mul_ediv k Q
  have rat : (q.num:ℝ) = (Q:ℝ)*q := by
    have h := congrArg (fun z : ℚ => (z:ℝ)) (Rat.den_mul_eq_num q)
    simpa only [Q,Int.cast_natCast,Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast] using h.symm
  dsimp only
  rw [he,Int.cast_mul,rat]
  linear_combination -(q:ℝ) * e

theorem total {d : ℕ} {u : X → Fin d → ℝ} (h : ∀ i, FewResidues (fun x => u x i)) :
    FewResidues (fun x => ∑ i, u x i) := by
  classical
  suffices hr : ∀ S : Finset (Fin d), FewResidues (fun x => ∑ i ∈ S, u x i) from hr _
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using (const (X := X) 0)
  | @insert a S ha ih => simpa only [sum_insert ha] using (h a).add ih

theorem bounded {B : ℝ} (hf : FewResidues f) (h : ∀ x, 0 ≤ f x ∧ f x ≤ B) :
    (Set.range f).Finite := by
  obtain ⟨S,hS,a⟩ := hf
  refine (hS.biUnion (fun r _ => (Set.finite_Icc ⌈-r⌉ ⌊B-r⌋).image
    (fun k : ℤ => r + (k : ℝ)))).subset ?_
  rintro _ ⟨x,rfl⟩
  obtain ⟨r,hr,k,eq⟩ := a x
  exact Set.mem_biUnion hr ⟨k,⟨Int.ceil_le.mpr (by linarith [(h x).1]),
    Int.le_floor.mpr (by linarith [(h x).2])⟩,eq.symm⟩

end FewResidues

variable {X : Type} {d : ℕ}

def finiteTypes (p : X → Price d) : Prop := ∀ i, FewResidues (fun x => (p x).val i)

theorem finiteTypes.reduce_step {p : X → Price d} (h : finiteTypes p) (T : ℕ) (a : Axis d) :
    finiteTypes (fun x => reduce T (p x) a) := by
  have hw : FewResidues (fun x => weight (p x)) :=
    FewResidues.total (u := fun x => (p x).val) h
  have hr : FewResidues (fun x => residual a (p x)) :=
    FewResidues.total (u := fun x i => |(p x).val i - weight (p x)*a.dir i|)
      fun i => ((h i).sub (hw.scale (a.q i))).absVal
  have hd : FewResidues (fun x => (a.D:ℝ) * residual a (p x)) := by
    simpa only [Rat.cast_natCast,mul_comm] using hr.scale (a.D:ℚ)
  have hu := (FewResidues.const (X := X) (T:ℝ)).either hd
    (fun x => max (T:ℝ) (a.D * residual a (p x))) (fun _ => max_choice _ _)
  have hs : FewResidues (fun x => reducedSize T a (p x)) :=
    hw.either hu _ (fun _ => min_choice _ _)
  intro i
  exact (h i).sub ((hw.sub hs).scale (a.q i))

theorem finiteTypes.after {C : Type} (f : C → Axis d) (T : ℕ) (L : List C)
    {p : X → Price d} (h : finiteTypes p) :
    finiteTypes (fun x => L.foldl (fun z c => reduce T z (f c)) (p x)) := by
  induction L generalizing p with
  | nil => exact h
  | cons c L ih => exact ih (h.reduce_step T (f c))

theorem finiteTypes.finite_image {p : X → Price d} (h : finiteTypes p)
    (B : ℝ) (bound : ∀ x, weight (p x) ≤ B) : (Set.range p).Finite := by
  classical
  have fin (i) : (Set.range fun x => (p x).val i).Finite := by
    apply (h i).bounded (B := B)
    exact fun x => ⟨(p x).property _,(single_le_sum (f := (p x).val)
      (fun j _ => (p x).property j) (mem_univ i)).trans (bound x)⟩
  let _ (i : Fin d) := (fin i).fintype
  let toGrid (u : ↥(Set.range p)) : ∀ i, ↥(Set.range fun x => (p x).val i) :=
    fun i => ⟨u.val.val i,by obtain ⟨y,e⟩ := u.property; exact ⟨y,by dsimp; rw [e]⟩⟩
  refine Set.finite_coe_iff.mp (Finite.of_injective toGrid ?_)
  intro u v he
  exact Subtype.ext (Subtype.ext (funext fun i => congrArg Subtype.val (congrFun he i)))

end SharpTailsProofs
