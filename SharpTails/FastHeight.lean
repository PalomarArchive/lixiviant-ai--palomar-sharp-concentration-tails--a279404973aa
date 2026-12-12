module

public import SharpTails.FastPath

@[expose] public section

noncomputable section

namespace SharpTailsProofs.Pricing.Graph

open Finset Relation

variable {d : ℕ} {E : Type} [Fintype E] (G : Graph d E)


structure Heights (H : G.Occ → Prop) (w : Fin d → ℝ) where
  P : ↥G.active → ℝ
  Y : ↥G.active → ↥G.active
  nonneg : ∀ x, 0 ≤ P x
  exactPath : ∀ {x y n o}, G.FastPath H x y n o →
    P y - P x = o + dot w y.val - dot w x.val
  same : ∀ {x y}, G.Link H x y → Y y = Y x
  comm : ∀ x, G.Link H x (Y x)
  min : ∀ x, P (Y x) = 0

variable {G} {H : G.Occ → Prop} {b : ↥G.active → ℝ}

theorem Cut.selector (C : G.Cut H b) (f : ↥G.active → ℝ) :
    ∃ Y : ↥G.active → ↥G.active, (∀ x, G.Link H x (Y x)) ∧
      (∀ x y, G.Link H x y → f (Y x) ≤ f y) ∧
      ∀ x y, G.Link H x y → Y y = Y x := by
  classical
  let T := fun x => {y | G.Link H x y ∧ ∀ z, G.Link H x z → f y ≤ f z}
  have ne : ∀ x, (T x).Nonempty := by
    intro x
    obtain ⟨y,hy,hm⟩ := exists_min_image (Link.finite C x).toFinset f
      ⟨x,((Link.finite C x).mem_toFinset).mpr (Link.refl _)⟩
    exact ⟨y,((Link.finite C x).mem_toFinset).mp hy,fun z hz => hm z (((Link.finite C x).mem_toFinset).mpr hz)⟩
  let pick := fun (A : Set ↥G.active) (h : A.Nonempty) => h.some
  refine ⟨fun x => pick (T x) (ne x),fun x => (ne x).some_mem.1,
    fun x => (ne x).some_mem.2,?_⟩
  intro x y l
  have eq : T y = T x := by
    ext z
    exact ⟨fun h => ⟨l.trans h.1,fun v a => h.2 v ((l.symm C).trans a)⟩,
      fun h => ⟨(l.symm C).trans h.1,fun v a => h.2 v (l.trans a)⟩⟩
  exact (show ∀ (A B : Set ↥G.active) (ha : A.Nonempty) (hb : B.Nonempty),
      A = B → pick A ha = pick B hb from fun _ _ _ _ eq => by subst_vars; rfl) _ _ _ _ eq

theorem Cut.heights (C : G.Cut H b) (w : Fin d → ℝ) :
    Nonempty (G.Heights H w) := by
  obtain ⟨base,comm,_,same⟩ := C.selector (fun _ => 0)
  choose n o path using fun x => (comm x).symm C
  let f := fun x : ↥G.active => o x + dot w x.val
  obtain ⟨Y,hY,hmin,eq⟩ := C.selector f
  refine ⟨⟨fun x => f x - f (Y x),Y,fun x => sub_nonneg.mpr (hmin x x (.refl _)),
    ?_,fun p => eq _ _ p,hY,fun x => by rw [eq _ _ (hY x),sub_self]⟩⟩
  intro x y m t p
  have l : G.Link H x y := ⟨_,_,p⟩
  have q := path y
  rw [same x y l] at q
  have h := q.unique ((path x).trans p) C
  rw [eq x y l]
  dsimp only [f]
  linarith

end SharpTailsProofs.Pricing.Graph
