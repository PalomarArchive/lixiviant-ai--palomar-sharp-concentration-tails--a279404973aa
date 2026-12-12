module

public import SharpTails.Height
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset Real


private abbrev Stock (d : ℕ) := Fin d → ℕ
private abbrev Rx (d : ℕ) := Stock d → Stock d → ℝ → ℝ → ℝ → Prop

private inductive Prep {d : ℕ} {I : Type} (R : Rx d) (b : Stock d → ℝ)
    (inc : ℝ → I → ℕ) : Stock d → (I → ℕ) → Prop
  | drop {x y v h o} : R x y v h o → b x ≤ v → b x + h < b y → Prep R b inc x 0
  | level {x y v h o n} : R x y v h o → b x ≤ v → b x + h = b y →
      Prep R b inc y n → Prep R b inc x (inc (v - b x) + n)

private theorem prep_exists {d : ℕ} {I : Type} {R : Rx d} {b : Stock d → ℝ}
    {X : Set (Stock d)} (inc : ℝ → I → ℕ)
    (law : ∀ a z v h o, R a z v h o → a ∈ X → b a ≤ v →
      z ∈ X ∧ b a + h ≤ b z)
    (strict : ∀ u z, Relation.ReflTransGen (budgetStep R) u z →
      z.1 = u.1 → z.2.2 < u.2.2 → z.2.1 < u.2.1)
    (x : Stock d) (hx : x ∈ X) (feas : escapeBudget R x (b x)) :
    ∃ n, Prep R b inc x n := by
  by_contra bad
  obtain ⟨w,u,z,P,Q,eq,_,neg⟩ := feas
  have aux {y} (path : Relation.ReflTransGen (budgetStep R) (x,b x,w) y) :
      y.1 ∈ X ∧ b y.1 = y.2.1 ∧ ¬∃ n, Prep R b inc y.1 n := by
    induction path with
    | refl => exact ⟨hx,rfl,bad⟩
    | @tail a a' _ e ih =>
      obtain ⟨v,h,o,he,hv,hq,_⟩ := e
      obtain ⟨ha,ba,no⟩ := ih
      rw [← ba] at hv
      obtain ⟨hy,le⟩ := law _ _ _ _ _ he ha hv
      rcases le.eq_or_lt with ht|ht
      · refine ⟨hy,by linarith,?_⟩
        rintro ⟨n,p⟩
        exact no ⟨_,.level he hv ht p⟩
      exact (no ⟨_,.drop he hv ht⟩).elim
  have e := (aux (P.trans Q)).2.1
  rw [eq] at e
  linarith [strict _ _ Q eq neg,(aux P).2.1]

private theorem translate_prep {d : ℕ} {I : Type} {R : Rx d} {b : Stock d → ℝ}
    {X : Set (Stock d)} {inc : ℝ → I → ℕ}
    (law : ∀ a z v h o, R a z v h o → a ∈ X → b a ≤ v →
      z ∈ X ∧ b a + h ≤ b z)
    (lift : ∀ a z v h o, R a z v h o → ∀ r, R (a+r) (z+r) v h o)
    (up : ∀ a ∈ X, ∀ r, a+r ∈ X) (mono : MonotoneOn b X)
    {x n} (p : Prep R b inc x n) (hx : x ∈ X) (r) (eq : b (x+r) = b x) :
    ∃ m ≤ n, Prep R b inc (x+r) m := by
  induction p with
  | @drop a z v h o e le lt =>
    have hz := (law _ _ _ _ _ e hx le).1
    have ge := mono hz (up z hz r) (show z ≤ z+r from fun i => Nat.le_add_right _ _)
    exact ⟨_,le_rfl,.drop (lift _ _ _ _ _ e r) (eq.trans_le le) (by linarith)⟩
  | @level a z v h o n e le ht _ ih =>
    have hz := (law _ _ _ _ _ e hx le).1
    have ge := mono hz (up z hz r) (show z ≤ z+r from fun i => Nat.le_add_right _ _)
    rcases ge.eq_or_lt with he|he
    · obtain ⟨m,hm,prep⟩ := ih hz he.symm
      refine ⟨_,?_,.level (lift _ _ _ _ _ e r) (eq.trans_le le) (by linarith) prep⟩
      rw [eq]
      exact add_le_add le_rfl hm
    · exact ⟨0,fun _ => Nat.zero_le _,.drop (lift _ _ _ _ _ e r) (eq.trans_le le) (by linarith)⟩

private theorem prep_basis {d : ℕ} {I : Type} [Finite I] {R : Rx d} {b : Stock d → ℝ}
    {X : Set (Stock d)} {inc : ℝ → I → ℕ} (fin : (b '' X).Finite)
    (law : ∀ a z v h o, R a z v h o → a ∈ X → b a ≤ v →
      z ∈ X ∧ b a + h ≤ b z)
    (lift : ∀ a z v h o, R a z v h o → ∀ r, R (a+r) (z+r) v h o)
    (up : ∀ a ∈ X, ∀ r, a+r ∈ X) (mono : MonotoneOn b X) :
    ∃ B : Set (I → ℕ), B.Finite ∧ ∀ x ∈ X, ∀ n, Prep R b inc x n →
      ∃ m ∈ B, m ≤ n ∧ Prep R b inc x m := by
  classical
  choose W hw hp cov using fun t : ℝ =>
    basis_below (fun q : Stock d × (I → ℕ) => q.1 ∈ X ∧ b q.1 = t ∧ Prep R b inc q.1 q.2)
  let L := ⋃ t ∈ b '' X, Prod.snd '' W t
  have hL : L.Finite := fin.biUnion (fun t _ => (hw t).image _)
  have box (n : I → ℕ) : (Set.Iic n).Finite := by
    refine (Set.finite_range (fun t : ∀ i, Fin (n i + 1) => fun i => (t i).val)).subset ?_
    exact fun m hm => ⟨fun i => ⟨m i,Nat.lt_succ_of_le (hm i)⟩,rfl⟩
  refine ⟨⋃ n ∈ L, Set.Iic n,hL.biUnion (fun n _ => box n),?_⟩
  intro x hx n pn
  obtain ⟨⟨y,k⟩,hy,h⟩ := cov (b x) (x,n) ⟨hx,rfl,pn⟩
  obtain ⟨hY,e,p⟩ := hp (b x) (y,k) hy
  have le : y ≤ x := h.1
  have he : y+(x-y) = x := funext fun i => Nat.add_sub_of_le (le i)
  have eq : b (y+(x-y)) = b y := by rw [he]; exact e.symm
  obtain ⟨m,hm,hp'⟩ := translate_prep law lift up mono p hY (x-y) eq
  rw [he] at hp'
  have hk : k ∈ L := Set.mem_biUnion (Set.mem_image_of_mem b hx) ⟨(y,k),hy,rfl⟩
  exact ⟨m,Set.mem_biUnion hk hm,hm.trans h.2,hp'⟩

private theorem ranks {S : Type} (T : Finset ℝ) (f : S → ℝ)
    (h1 : 1 ∈ T) (lo : ∀ x ∈ T, 1 ≤ x) (hf : ∀ s, f s ∈ T) :
    ∃ τ : ℕ → ℝ, Monotone τ ∧ τ 0 = 1 ∧ (∀ n, τ n ∈ T) ∧
      ∃ j : S → ℕ, (∀ s, j s < T.card) ∧ ∀ s, τ (j s) = f s := by
  let e := T.orderIsoOfFin rfl
  have hc : 0 < T.card := card_pos.mpr ⟨1,h1⟩
  let clip := fun n : ℕ => (⟨min n (T.card - 1),by omega⟩ : Fin T.card)
  let τ := fun n => (e (clip n)).val
  have mono : Monotone τ := fun a b hab => e.monotone (show clip a ≤ clip b from
    min_le_min_right _ hab)
  have hm (n) : τ n ∈ T := (e (clip n)).property
  have eq (x : ↥T) : τ (e.symm x).val = x.val := by
    have he : clip (e.symm x).val = e.symm x :=
      Fin.ext (min_eq_left (by have := (e.symm x).isLt; omega))
    simp [τ,he]
  refine ⟨τ,mono,le_antisymm ?_ (lo _ (hm 0)),hm,
    fun s => (e.symm ⟨_,hf s⟩).val,fun s => (e.symm ⟨_,hf s⟩).isLt,fun s => eq ⟨_,hf s⟩⟩
  exact (mono (Nat.zero_le _)).trans_eq (eq ⟨1,h1⟩)

private theorem weights {d : ℕ} {I : Type} [Fintype I] {R : Rx d}
    {b : Stock d → ℝ} {X : Set (Stock d)} {inc : ℝ → I → ℕ}
    (B : Finset (I → ℕ))
    (cover : ∀ x ∈ X, ∀ n, Prep R b inc x n → ∃ m ∈ B, m ≤ n ∧ Prep R b inc x m)
    (existsP : ∀ x ∈ X, ∃ n, Prep R b inc x n)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ f : Stock d → ℝ, ∀ x ∈ X, (∃ n ∈ B, Prep R b inc x n ∧
        f x = 1 + ∑ i, (n i : ℝ)*w i) ∧
      ∀ m, Prep R b inc x m → f x ≤ 1 + ∑ i, (m i : ℝ)*w i := by
  classical
  let cost := fun n : I → ℕ => 1 + ∑ i, (n i : ℝ)*w i
  have one (x : Stock d) : ∃ a : ℝ, x ∈ X →
      (∃ n ∈ B, Prep R b inc x n ∧ a = cost n) ∧
      ∀ m, Prep R b inc x m → a ≤ cost m := by
    by_cases hx : x ∈ X
    · obtain ⟨n,p⟩ := existsP x hx
      obtain ⟨m,hm,_,hp⟩ := cover _ hx n p
      obtain ⟨k,hk,minK⟩ := Finset.exists_min_image
        (B.filter (Prep R b inc x)) cost ⟨m,mem_filter.mpr ⟨hm,hp⟩⟩
      refine ⟨cost k,fun _ => ⟨⟨k,(mem_filter.mp hk).1,(mem_filter.mp hk).2,rfl⟩,?_⟩⟩
      intro l pl
      obtain ⟨z,hz,le,pz⟩ := cover _ hx l pl
      refine (minK z (mem_filter.mpr ⟨hz,pz⟩)).trans ?_
      exact add_le_add le_rfl (sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le i)) (hw i)))
    exact ⟨0,fun h => (hx h).elim⟩
  choose f hf using one
  exact ⟨f,hf⟩

/-- A lifted return follows matching complexes. The second coordinate
is the exact source score and the third counts the number of steps. -/
def matchedLink {d : ℕ} (R : (Fin d → ℕ) → (Fin d → ℕ) → ℝ → ℝ → ℝ → Prop)
    (x y : (Fin d → ℕ) × ℝ × ℕ) : Prop :=
  ∃ o, R x.1 y.1 x.2.1 (y.2.1-x.2.1) o ∧ y.2.2 = x.2.2 + 1

private theorem return_estimate {d : ℕ} {R : Rx d} {b f : Stock d → ℝ}
    {X : Set (Stock d)} {A : ℝ} {x y}
    (path : Relation.ReflTransGen (matchedLink R) x y)
    (hx : x.1 ∈ X) (ord : b x.1 ≤ x.2.1)
    (law : ∀ a z v h o, R a z v h o → a ∈ X → b a ≤ v →
      z ∈ X ∧ b a+h ≤ b z)
    (cost : ∀ a z v h o, R a z v h o → a ∈ X → b a ≤ v →
      (b a+h = b z → f a ≤ exp (-A*(v-b a)) + f z) ∧ (b a+h < b z → f a = 1)) :
    (y.1 ∈ X ∧ y.2.1 - b y.1 = x.2.1 - b x.1 ∧
        f x.1 ≤ y.2.2 * exp (-A*(x.2.1-b x.1)) + f y.1) ∨
      f x.1 ≤ y.2.2 * exp (-A*(x.2.1-b x.1)) + 1 := by
  induction path with
  | refl =>
    left
    exact ⟨hx,rfl,le_add_of_nonneg_left (by positivity)⟩
  | @tail u v _ e ih =>
    obtain ⟨o,he,hc⟩ := e
    rw [hc,Nat.cast_add,Nat.cast_one]
    have hp := Real.exp_pos (-A*(x.2.1-b x.1))
    rcases ih with ⟨hu,eq,le⟩|le
    · have ho : b u.1 ≤ u.2.1 := by linarith
      obtain ⟨hv,lt⟩ := law _ _ _ _ _ he hu ho
      obtain ⟨ec,dc⟩ := cost _ _ _ _ _ he hu ho
      rcases lt.eq_or_lt with h|h
      · have eh := ec h
        rw [eq] at eh
        exact .inl ⟨hv,by linarith,by linarith⟩
      exact .inr (by linarith [dc h])
    exact .inr (by linarith)

private theorem optimal_cost {d : ℕ} {R : Rx d} {b : Stock d → ℝ}
    {X : Set (Stock d)} {I : Type} [Fintype I] {inc : ℝ → I → ℕ}
    {A : ℝ} {w : I → ℝ} {f : Stock d → ℝ}
    (mono : ∀ i, 0 ≤ w i)
    (hinc : ∀ a z v h o, R a z v h o → a ∈ X → b a ≤ v →
      ∑ i, ((inc (v-b a) i : ℕ) : ℝ) * w i = exp (-A*(v-b a)))
    (law : ∀ a z v h o, R a z v h o → a ∈ X → b a ≤ v →
      z ∈ X ∧ b a+h ≤ b z ∧ (b a < v → b z = b a + h))
    (opt : ∀ x ∈ X, (∃ n, Prep R b inc x n ∧ f x = 1 + ∑ i, (n i : ℝ)*w i) ∧
      ∀ m, Prep R b inc x m → f x ≤ 1 + ∑ i, (m i : ℝ)*w i)
    (C : ℕ) (hc : 1 ≤ C)
    (back : ∀ a z v h o, R a z v h o → ∃ n ≤ C,
      Relation.ReflTransGen (matchedLink R) (z,v+h,0) (a,v,n)) :
    (∀ a z v h o, R a z v h o → a ∈ X → b a ≤ v → b a + h = b z →
      |f z - f a| ≤ C * exp (-A*(v-b a))) ∧
    ∀ a ∈ X, ∃ z v h o, R a z v h o ∧ b a ≤ v ∧
      ((b a = v ∧ b a + h < b z) ∨
       (b a + h = b z ∧ f z + exp (-A*(v-b a)) ≤ f a)) := by
  have low (x) (hx : x ∈ X) : 1 ≤ f x := by
    obtain ⟨n,_,e⟩ := (opt x hx).1
    rw [e]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => mul_nonneg (by positivity) (mono i))
  have val (x y v h o) (e : R x y v h o) (hx : x ∈ X) (le : b x ≤ v) :
      (b x+h = b y → f x ≤ exp (-A*(v-b x)) + f y) ∧ (b x+h < b y → f x = 1) := by
    constructor
    · intro eq
      obtain ⟨n,p,hf⟩ := (opt y (law _ _ _ _ _ e hx le).1).1
      have hh := (opt x hx).2 _ (.level e le eq p)
      simp only [Pi.add_apply, Nat.cast_add, add_mul, sum_add_distrib] at hh
      linarith [hinc _ _ _ _ _ e hx le]
    · intro hlt
      apply le_antisymm _ (low x hx)
      simpa using (opt x hx).2 _ (.drop e le hlt)
  constructor
  · intro a z v h o e ha le eq
    have hz := (law _ _ _ _ _ e ha le).1
    have pos := Real.exp_pos (-A*(v-b a))
    have hC : (1 : ℝ) ≤ C := by exact_mod_cast hc
    rw [abs_le]
    refine ⟨by linarith [(val _ _ _ _ _ e ha le).1 eq,mul_le_mul_of_nonneg_right hC pos.le],?_⟩
    obtain ⟨n,hn,p⟩ := back _ _ _ _ _ e
    have hne : b z ≤ v+h := by linarith
    have tr := return_estimate p hz hne
      (fun a z v h o e ha l => ⟨(law a z v h o e ha l).1,(law a z v h o e ha l).2.1⟩) val
    simp only [show v+h-b z = v-b a by linarith] at tr
    have ge := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) pos.le
    rcases tr with ⟨_,_,q⟩|q <;> linarith [low a ha]
  · intro a ha
    obtain ⟨n,p,hf⟩ := (opt a ha).1
    cases p with
    | @drop _ z v h o e le lt =>
      have eq := le.eq_or_lt.resolve_right fun l => lt.ne (law _ _ _ _ _ e ha le |>.2.2 l).symm
      exact ⟨z,v,h,o,e,le,.inl ⟨eq,lt⟩⟩
    | @level _ z v h o m e le eq pm =>
      refine ⟨z,v,h,o,e,le,.inr ⟨eq,?_⟩⟩
      simp only [Pi.add_apply, Nat.cast_add, add_mul, sum_add_distrib] at hf
      linarith [hinc _ _ _ _ _ e ha le,(opt z (law _ _ _ _ _ e ha le).1).2 m pm]


private theorem rank_family {d : ℕ} {R : Rx d} {X : Set (Stock d)} {b : Stock d → ℝ}
    (V : Set ℝ) (hV : V.Finite) (scores : ∀ x y v h o, R x y v h o → v ∈ V)
    (fin : (b '' X).Finite)
    (law : ∀ a z v h o, R a z v h o → a ∈ X → b a ≤ v →
      z ∈ X ∧ b a + h ≤ b z)
    (lift : ∀ a z v h o, R a z v h o → ∀ r, R (a+r) (z+r) v h o)
    (up : ∀ a ∈ X, ∀ r, a+r ∈ X) (mono : MonotoneOn b X)
    (strict : ∀ u z, Relation.ReflTransGen (budgetStep R) u z →
      z.1 = u.1 → z.2.2 < u.2.2 → z.2.1 < u.2.1)
    (feas : ∀ x ∈ X, escapeBudget R x (b x)) :
    ∃ (I : Type) (_inst : Fintype I) (inc : ℝ → I → ℕ) (N : ℕ) (M : ℝ),
      0 ≤ M ∧ ∀ A : ℝ, 0 ≤ A → ∃ (τ : ℕ → ℝ) (j : Stock d → ℕ) (w : I → ℝ),
        Monotone τ ∧ τ 0 = 1 ∧ τ N ≤ 1+M ∧ (∀ i, 0 ≤ w i) ∧
        (∀ a z v h o, R a z v h o → a ∈ X → b a ≤ v →
          ∑ i, (inc (v-b a) i : ℝ)*w i = exp (-A*(v-b a))) ∧
        ∀ x ∈ X, j x ≤ N ∧ (∃ n, Prep R b inc x n ∧ τ (j x) = 1+∑ i,(n i:ℝ)*w i) ∧
          ∀ m, Prep R b inc x m → τ (j x) ≤ 1+∑ i,(m i:ℝ)*w i := by
  classical
  let U := (fun p : ℝ × ℝ => max 0 (p.1-p.2)) '' (V ×ˢ (b '' X))
  have hU : U.Finite := (hV.prod fin).image _
  let I := ↥U
  let _ : Fintype I := hU.fintype
  let inc := fun (t : ℝ) (i : I) => if i.val = t then (1 : ℕ) else 0
  obtain ⟨L,hL,cov⟩ := prep_basis (inc := inc) fin law lift up mono
  let B := insert 0 hL.toFinset
  have cover : ∀ x ∈ X, ∀ n, Prep R b inc x n → ∃ m ∈ B, m ≤ n ∧ Prep R b inc x m := by
    intro x hx n pn
    obtain ⟨m,hm,h,p⟩ := cov x hx n pn
    exact ⟨m, mem_insert_of_mem (hL.mem_toFinset.mpr hm), h, p⟩
  have ex : ∀ x ∈ X, ∃ n, Prep R b inc x n :=
    fun x hx => prep_exists inc law strict x hx (feas x hx)
  let M := B.sup fun n => ∑ i, n i
  refine ⟨I, inferInstance, inc, B.card, (M : ℝ), Nat.cast_nonneg _, ?_⟩
  intro A hA
  let w := fun i : I => exp (-A * i.val)
  have hw : ∀ i, 0 ≤ w i := fun i => (exp_pos _).le
  have hi : ∀ i, w i ≤ 1 := by
    intro i
    apply exp_le_one_iff.mpr
    apply mul_nonpos_of_nonpos_of_nonneg (by linarith only [hA])
    obtain ⟨p,_,hp⟩ := i.property
    exact (le_max_left _ _).trans_eq hp
  obtain ⟨f,hf⟩ := weights B cover ex w hw
  let cost := fun n : I → ℕ => 1 + ∑ i, (n i : ℝ)*w i
  let T := B.image cost
  have h1 : 1 ∈ T := mem_image.mpr ⟨0, mem_insert_self _ _, by simp [cost]⟩
  have low : ∀ t ∈ T, 1 ≤ t := by
    intro t ht
    obtain ⟨n,_,rfl⟩ := mem_image.mp ht
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hw i))
  have high : ∀ t ∈ T, t ≤ 1 + (M : ℝ) := by
    intro t ht
    obtain ⟨n,hn,rfl⟩ := mem_image.mp ht
    have h : ∑ i, n i ≤ M := le_sup (f := fun n : I → ℕ => ∑ i, n i) hn
    have h' : ∑ i, (n i : ℝ) ≤ (M : ℝ) := by exact_mod_cast h
    exact add_le_add le_rfl ((sum_le_sum fun i _ =>
      mul_le_of_le_one_right (Nat.cast_nonneg (n i)) (hi i)).trans h')
  have hf' : ∀ s : ↥X, f s.val ∈ T := by
    intro s
    obtain ⟨n,hn,_,he⟩ := (hf _ s.property).1
    exact mem_image.mpr ⟨n,hn,he.symm⟩
  obtain ⟨τ,ht,h0,hm,j,hj,he⟩ := ranks T (fun s : ↥X => f s.val) h1 low hf'
  let rank := fun x => if hx : x ∈ X then j ⟨x,hx⟩ else 0
  refine ⟨τ,rank,w,ht,h0,high _ (hm _),hw,?_,?_⟩
  · intro a z v h o e ha le
    have hmem : v-b a ∈ U :=
      ⟨(v,b a),⟨scores _ _ _ _ _ e, Set.mem_image_of_mem b ha⟩, max_eq_right (sub_nonneg.mpr le)⟩
    let t : I := ⟨v-b a,hmem⟩
    rw [sum_eq_single t]
    · simp [inc, t, w]
    · intro i _ ne
      have hne : i.val ≠ v-b a := fun h => ne (Subtype.ext h)
      simp [inc, hne]
    · exact fun h => (h (mem_univ _)).elim
  intro x hx
  have eq : rank x = j ⟨x,hx⟩ := dite_eq_left hx
  rw [eq, he ⟨x,hx⟩]
  obtain ⟨⟨n,_,hp,hn⟩,hopt⟩ := hf x hx
  exact ⟨(hj _).le.trans card_image_le, ⟨n,hp,hn⟩, hopt⟩

/-- Section 6.1. Uniformly in the pressure A, a bounded number of ranks
suffices to control cost changes along level edges and furnish a drop or
a decreasing preparation edge at every active stock. -/
theorem ranked_preparation {d : ℕ}
    (R : (Fin d → ℕ) → (Fin d → ℕ) → ℝ → ℝ → ℝ → Prop)
    (V : Set ℝ) (hV : V.Finite)
    (scores : ∀ x y v h o, R x y v h o → v ∈ V)
    (lift : ∀ x y v h o, R x y v h o → ∀ r, R (x+r) (y+r) v h o)
    (back : ∀ x y v h o, R x y v h o →
      Relation.ReflTransGen (budgetStep R) (y,v+h,o) (x,v,0))
    (strict : ∀ u z, Relation.ReflTransGen (budgetStep R) u z →
      z.1 = u.1 → z.2.2 < u.2.2 → z.2.1 < u.2.1)
    (C : ℕ) (hc : 1 ≤ C)
    (ret : ∀ a z v h o, R a z v h o → ∃ n ≤ C,
      Relation.ReflTransGen (matchedLink R) (z,v+h,0) (a,v,n)) :
    let b := bestBudget R
    ∃ (N : ℕ) (M : ℝ), 0 ≤ M ∧ ∀ A : ℝ, 0 ≤ A →
      ∃ (τ : ℕ → ℝ) (j : (Fin d → ℕ) → ℕ),
        Monotone τ ∧ τ 0 = 1 ∧ τ N ≤ 1+M ∧ (∀ x ∈ activeStocks R, j x ≤ N) ∧
        (∀ a z v h o, R a z v h o → a ∈ activeStocks R → b a ≤ v → b a + h = b z →
          |τ (j z) - τ (j a)| ≤ C * exp (-A*(v-b a))) ∧
        ∀ a ∈ activeStocks R, ∃ z v h o, R a z v h o ∧ b a ≤ v ∧
          ((b a = v ∧ b a + h < b z) ∨
          (b a + h = b z ∧ τ (j z) + exp (-A*(v-b a)) ≤ τ (j a))) := by
  intro b
  let X := activeStocks R
  obtain ⟨maxb,fin,up,mono,_⟩ := active_records R V hV scores lift back
  obtain ⟨M,hM⟩ := hV.bddAbove
  have cap : ∀ x y v h o, R x y v h o → v ≤ M :=
    fun x y v h o e => hM (scores x y v h o e)
  have law (x y v h o) (e : R x y v h o) (hx : x ∈ X) (hv : b x ≤ v) :
      y ∈ X ∧ b x + h ≤ b y ∧ (b x < v → b y = b x + h) := by
    obtain ⟨hy,hu,hl⟩ := budget_transmission cap e (back _ _ _ _ _ e) hx
    change min v (b y - h) ≤ b x at hu
    change min (v+h) (b x+h) ≤ b y at hl
    rw [min_eq_right (by linarith : b x+h ≤ v+h)] at hl
    refine ⟨hy,hl,?_⟩
    intro hlt
    rcases min_le_iff.mp hu with q|q <;> linarith
  obtain ⟨I,inst,inc,N,L,hL,fam⟩ := rank_family V hV scores fin
    (fun a z v h o e ha le => ⟨(law a z v h o e ha le).1,(law a z v h o e ha le).2.1⟩)
    lift up mono strict (fun x hx => (maxb x hx).1)
  refine ⟨N,L,hL,?_⟩
  intro A hA
  obtain ⟨τ,j,w,mt,t0,tN,hw,val,opt⟩ := fam A hA
  refine ⟨τ,j,mt,t0,tN,fun x hx => (opt x hx).1,?_⟩
  exact optimal_cost (f := fun x => τ (j x)) hw val law (fun x hx => (opt x hx).2) C hc ret

end SharpTailsProofs
