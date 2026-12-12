module

public import SharpTails.FastPath

@[expose] public section

noncomputable section

namespace SharpTailsProofs.Pricing.Graph

open Finset Relation

variable {d : ℕ} {E : Type} [Fintype E] (G : Graph d E)


def Listed (b : ↥G.active → ℝ) (W : Set (↥G.active × ↥G.active))
    (x y z : ↥G.active) : Prop :=
  ∃ p ∈ W, p.1.val ≤ x.val ∧ b x = b p.1 ∧
    ∃ r, y.val = p.1.val + r ∧ b y = b p.1 ∧ z.val = p.2.val + r

variable {G} {H : G.Occ → Prop} {b : ↥G.active → ℝ}

/- Retain both endpoint colors. Translating from the final endpoint first
leaves a smaller pair whose endpoints have the original source color. -/
theorem Cut.listed (C : G.Cut H b) :
    ∃ W : Set (↥G.active × ↥G.active), W.Finite ∧
    (∀ p ∈ W, p.1 ≠ p.2 ∧ G.Link H p.1 p.2) ∧
    ∀ x z, G.Link H x z → ReflTransGen (G.Listed b W x) x z := by
  let P := fun (s : ℝ × ℝ) (t : Stock d × Stock d × Stock d) =>
    t.2.1 ≠ t.2.2 ∧ ∃ x y : ↥G.active, x.val = t.1 + t.2.1 ∧ y.val = t.1 + t.2.2 ∧
      b x = s.1 ∧ b y = s.2 ∧ G.Link H x y
  choose B fin valB cov using fun s => basis_below (P s)
  let f := fun t : Stock d × Stock d × Stock d => (t.1 + t.2.1,t.1 + t.2.2)
  let g := fun p : ↥G.active × ↥G.active => (p.1.val,p.2.val)
  have gi : Function.Injective g := fun _ _ eq =>
    Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (Subtype.ext (congrArg Prod.snd eq))
  let T := ⋃ s ∈ Set.range b ×ˢ Set.range b, B s
  have ft : T.Finite := (C.colors.prod C.colors).biUnion fun s _ => fin s
  let W := {p : ↥G.active × ↥G.active | p ∈ g ⁻¹' (f '' T) ∧ p.1 ≠ p.2 ∧ G.Link H p.1 p.2}
  refine ⟨W,((ft.image f).preimage gi.injOn).subset (fun _ h => h.1),fun _ h => h.2,?_⟩
  intro x z h
  suffices aux : ∀ ab : Stock d × Stock d, ∀ (D : Stock d) (y : ↥G.active),
      D + ab.1 = x.val → D + ab.2 = y.val → G.Link H x y →
      ReflTransGen (G.Listed b W x) x y from
    aux (x.val,z.val) 0 z (zero_add _) (zero_add _) h
  intro ab
  induction ab using (wellFounded_lt (α := Stock d × Stock d)).induction with
  | h ab ih =>
    obtain ⟨a,t⟩ := ab
    intro D y ex ey hab
    change D + a = x.val at ex
    change D + t = y.val at ey
    by_cases he : a = t
    · have eq : x = y := Subtype.ext (ex.symm.trans (by rw [he]; exact ey))
      rw [eq]
    obtain ⟨⟨c,u,v⟩,hm,hle⟩ := cov (b x,b y) (D,a,t) ⟨he,x,y,ex.symm,ey.symm,rfl,rfl,hab⟩
    have hc : c ≤ D := hle.1
    have hu : u ≤ a := hle.2.1
    have hv : v ≤ t := hle.2.2
    obtain ⟨hne,U,V,hU,hV,bU,bV,L⟩ := valB _ _ hm
    change U.val = c+u at hU
    change V.val = c+v at hV
    have lt : (a-u,t-v) < (a,t) := by
      apply lt_of_le_not_ge
      · exact ⟨fun i => Nat.sub_le _ _,fun i => Nat.sub_le _ _⟩
      intro hg
      apply hne
      change u = v
      funext i
      have h1 : a i ≤ a i - u i := hg.1 i
      have h2 : t i ≤ t i - v i := hg.2 i
      have hu1 : u i ≤ a i := hu i
      have hv1 : v i ≤ t i := hv i
      omega
    let r := D-c+(t-v)
    have e1 : c+u+r = D+u+(t-v) := by
      funext i
      simp only [r,Pi.add_apply,Pi.sub_apply]
      have hc1 : c i ≤ D i := hc i
      omega
    have e2 : y.val = V.val+r := by
      rw [hV,← ey]
      funext i
      simp only [r,Pi.add_apply,Pi.sub_apply]
      have hc1 : c i ≤ D i := hc i
      have hv1 : v i ≤ t i := hv i
      omega
    obtain ⟨_,_,q⟩ := L.symm C
    obtain ⟨w,ew,bw,path⟩ := q.shift C r e2 bV.symm
    have hy : D+u+(a-u) = x.val := by
      rw [← ex,add_assoc,show u+(a-u) = a from funext fun i => Nat.add_sub_of_le (hu i)]
    have en : U.val ≤ x.val := by rw [hU,← ex]; exact add_le_add hc hu
    have mem : (U,V) ∈ W := by
      refine ⟨⟨(c,u,v),Set.mem_biUnion ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩ hm,Prod.ext hU.symm hV.symm⟩,?_,L⟩
      intro eq
      change U = V at eq
      exact hne (add_left_cancel (hU.symm.trans ((congrArg Subtype.val eq).trans hV)))
    exact (ih (a-u,t-v) lt (D+u) w hy
      (by change D+u+(t-v) = w.val; rw [ew,hU,e1]) (hab.trans ⟨_,_,path⟩)).tail
      ⟨(U,V),mem,en,bU.symm,r,ew,bw,e2⟩

end SharpTailsProofs.Pricing.Graph
