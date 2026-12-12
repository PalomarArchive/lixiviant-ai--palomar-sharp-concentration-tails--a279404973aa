module

public import SharpTails.FastWord
public import SharpTails.FastGap

@[expose] public section

noncomputable section

namespace SharpTailsProofs.Pricing.Graph

open Finset Relation

variable {d : ℕ} {E : Type} [Fintype E] (G : Graph d E)


/- Data for one high component cut, in the order used by Iter.Move. -/
structure Fast (H : G.Occ → Prop) (w : Fin d → ℝ) (L : ℕ) (ρ D : ℝ) where
  P : ↥G.active → ℝ
  Y : ↥G.active → ↥G.active
  nonneg : ∀ x, 0 ≤ P x
  exactFast : ∀ e, H e →
    P (G.rows.r e) - P (G.rows.l e) =
      score w 1 (G.dst e.2.val) - score w 1 (G.src e.2.val) ∧ Y (G.rows.r e) = Y (G.rows.l e)
  move : ↥G.active → ↥G.active → Prop
  word : ∀ x y, move x y → ∃ (n : ℕ) (p : ℕ → ↥G.active) (e : ℕ → G.Occ),
    n ≤ L ∧ p 0 = x ∧ p n = y ∧
    ∀ j < n, G.rows.l (e j) = p j ∧ G.rows.r (e j) = p (j+1) ∧
      H (e j) ∧ P (p j) - P x ≤ D
  size : Fin L → ℝ
  sizePos : ∀ j, ρ ≤ size j
  down : ∀ x, 0 < P x → ∃ y j, move x y ∧ P x - P y = size j ∧ Y y = Y x
  flat : ∀ x, P x = 0 → ∃ (n : ℕ) (p : ℕ → ↥G.active), p 0 = x ∧ p n = Y x ∧
    (∀ j ≤ n, P (p j) = 0) ∧ (∀ j < n, move (p j) (p (j+1)))

def Short (H : G.Occ → Prop) (K : ℕ) (x y : ↥G.active) : Prop :=
  ∃ n o, n ≠ 0 ∧ n ≤ K ∧ G.FastPath H x y n o

variable {G} {H : G.Occ → Prop} {b : ↥G.active → ℝ} {K : ℕ} {w : Fin d → ℝ}
  {W : Set (↥G.active × ↥G.active)}

theorem Short.translate {u v x : ↥G.active} (p : G.Short H K u v) (C : G.Cut H b)
    (A : G.Heights H w) (r : Stock d) (eq : x.val = u.val + r) (col : b x = b u) :
    ∃ y : ↥G.active, y.val = v.val + r ∧ G.Short H K x y ∧
      A.P x - A.P y = A.P u - A.P v := by
  obtain ⟨n,o,ne,le,path⟩ := p
  obtain ⟨y,ey,_,a⟩ := path.shift C r eq col
  refine ⟨y,ey,⟨_,_,ne,le,a⟩,?_⟩
  have e := A.exactPath a
  rw [eq,ey,dot_add,dot_add] at e
  linarith [A.exactPath path]

theorem Listed.both {x y z : ↥G.active} (h : G.Listed b W x y z)
    (C : G.Cut H b) (A : G.Heights H w) (short : ∀ p ∈ W, G.Short H K p.1 p.2) :
    G.Short H K y z ∧ ∃ p ∈ W, ∃ v, G.Short H K x v ∧
      A.P x - A.P v = A.P p.1 - A.P p.2 ∧ A.P y - A.P z = A.P x - A.P v := by
  obtain ⟨p,hp,en,bx,r,ey,by',ez⟩ := h
  obtain ⟨u,eu,su,du⟩ := (short p hp).translate C A r ey by'
  have eq : u = z := Subtype.ext (eu.trans ez.symm)
  subst u
  obtain ⟨v,_,sv,dv⟩ := (short p hp).translate C A (x.val-p.1.val)
    (funext fun i => Nat.add_sub_of_le (en i)).symm bx
  exact ⟨su,p,hp,v,sv,dv,du.trans dv.symm⟩

theorem Heights.lower (A : G.Heights H w) (C : G.Cut H b)
    (short : ∀ p ∈ W, G.Short H K p.1 p.2)
    (paths : ∀ x z, G.Link H x z → ReflTransGen (G.Listed b W x) x z)
    (x : ↥G.active) (hx : 0 < A.P x) :
    ∃ p ∈ W, ∃ v, G.Short H K x v ∧ A.P x - A.P v = A.P p.1 - A.P p.2 ∧ A.P v < A.P x := by
  by_contra! h
  have le : ∀ y, ReflTransGen (G.Listed b W x) x y → A.P x ≤ A.P y := by
    intro y q
    induction q with
    | refl => exact le_rfl
    | tail _ edge ih =>
      obtain ⟨_,p,hp,v,sv,dv,eq⟩ := edge.both C A short
      linarith [h p hp v sv dv]
  exact hx.not_ge ((le _ (paths _ _ (A.comm x))).trans (A.min x).le)

theorem Heights.flat (A : G.Heights H w) (C : G.Cut H b)
    (short : ∀ p ∈ W, G.Short H K p.1 p.2)
    (paths : ∀ x z, G.Link H x z → ReflTransGen (G.Listed b W x) x z)
    (x : ↥G.active) (hx : A.P x = 0) :
    ReflTransGen (fun y z => G.Short H K y z ∧ A.P z = 0) x (A.Y x) := by
  suffices aux : ∀ y, ReflTransGen (G.Listed b W x) x y → A.P y = 0 →
      ReflTransGen (fun y z => G.Short H K y z ∧ A.P z = 0) x y from
    aux _ (paths _ _ (A.comm x)) (A.min x)
  intro y q
  induction q with
  | refl => exact fun _ => .refl
  | @tail a z _ edge ih =>
    intro hz
    obtain ⟨s,_,_,v,_,_,eq⟩ := edge.both C A short
    exact (ih (by linarith [A.nonneg a,A.nonneg v])).tail ⟨s,hz⟩

/- The length bound precedes all residual prices, and the positive gap
is uniform over any one family with finitely many fractional parts. -/
theorem Cut.fast (C : G.Cut H b) :
    ∃ K : ℕ, ∀ {X : Type} (w : X → Fin d → ℝ), (∀ i, FewResidues (fun x => w x i)) →
      ∃ r : ℝ, 0 < r ∧ ∀ x L ρ D, K ≤ L → ρ ≤ r → 0 ≤ D →
        (∀ e : G.Occ, H e → K *
          |score (w x) 1 (G.dst e.2.val) - score (w x) 1 (G.src e.2.val)| ≤ D) →
        Nonempty (G.Fast H (w x) L ρ D) := by
  classical
  obtain ⟨W,fin,val,paths⟩ := C.listed
  let : Fintype ↥W := fin.fintype
  choose n o path using fun p : ↥W => (val p.val p.property).2
  let K := Fintype.card ↥W + univ.sup n
  have short : ∀ p ∈ W, G.Short H K p.1 p.2 := by
    intro p hp
    let i : ↥W := ⟨p,hp⟩
    have le : n i ≤ K := (le_sup (f := n) (mem_univ i)).trans (Nat.le_add_left _ _)
    refine ⟨n i,o i,?_,le,path i⟩
    have aux : ∀ {x y k t}, G.FastPath H x y k t → k = 0 → x = y := by
      intro x y k t q
      cases q with
      | refl => exact fun _ => rfl
      | tail => simp
    exact fun h => (val p hp).1 (aux (path i) h)
  refine ⟨K,?_⟩
  intro X w hw
  let f := fun (p : ↥W) x => dot (w x) p.val.1.val - (o p + dot (w x) p.val.2.val)
  have hf : ∀ p, FewResidues (f p) := fun p =>
    (dot_residues w hw _).sub ((FewResidues.const (o p)).add (dot_residues w hw _))
  obtain ⟨r,hr,table⟩ := gap_table f hf
  refine ⟨r,hr,?_⟩
  intro a L ρ D le low d0 small
  obtain ⟨A⟩ := C.heights (w a)
  obtain ⟨size,hs,hf'⟩ := table a L ((Nat.le_add_right _ _).trans le)
  refine ⟨⟨A.P,A.Y,A.nonneg,?_,G.Short H K,?_,size,fun j => low.trans (hs j),?_,?_⟩⟩
  · intro e he
    exact ⟨A.edge e he,A.same ⟨1,0 + G.output e,FastPath.tail .refl e he rfl⟩⟩
  · rintro x y ⟨m,t,ne,bound,q⟩
    obtain ⟨p,e,hp,hm,h⟩ := q.word A ne bound d0 small
    exact ⟨m,p,e,bound.trans le,hp,hm,h⟩
  · intro x hx
    obtain ⟨p,hp,y,s,drop,lt⟩ := A.lower C short paths x hx
    let i : ↥W := ⟨p,hp⟩
    have eq : A.P x - A.P y = f i a := by
      rw [drop]
      change A.P i.val.1 - A.P i.val.2 =
        dot (w a) i.val.1.val - (o i + dot (w a) i.val.2.val)
      linarith [A.exactPath (path i)]
    obtain ⟨j,hj⟩ := hf' i (eq ▸ sub_pos.mpr lt)
    refine ⟨y,j,s,eq.trans hj,?_⟩
    obtain ⟨_,_,_,_,q⟩ := s
    exact A.same ⟨_,_,q⟩
  · intro x hx
    exact flatArray (A.flat C short paths x hx) hx

end SharpTailsProofs.Pricing.Graph
