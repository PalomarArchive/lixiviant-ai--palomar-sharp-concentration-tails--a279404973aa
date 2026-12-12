module

public import SharpTails.IterList

@[expose] public section

noncomputable section

namespace SharpTailsProofs
namespace Iter

open Real Finset

variable {S E : Type} {F : Rows S E} {z t : Price E} {b : S → ℝ} {L : Limits}

structure Wider (L H : Limits) : Prop where
  B : L.B ≤ H.B
  δ : H.δ₀ ≤ L.δ₀
  ρ : H.ρ ≤ L.ρ
  J : L.J ≤ H.J
  n : L.L ≤ H.L

def Move.widen {H : Limits} (D : Move F z t b L) (w : Wider L H) : Move F z t b H where
  δ := D.δ
  gap := w.δ.trans D.gap
  unit := D.unit
  shrink := D.shrink
  values := D.values
  cover := D.cover
  rangeBound := D.rangeBound.trans w.n
  bound x := (D.bound x).trans w.B
  v := D.v
  v' := D.v'
  M := D.M
  N := D.N
  srcT := D.srcT
  dstT := D.dstT
  srcZ := D.srcZ
  dstZ := D.dstZ
  vpos := D.vpos
  small := D.small
  attain x := by
    obtain ⟨n,c,p,e,A,W,hn,h⟩ := D.attain x
    exact ⟨n,c,p,e,A,W,hn.trans w.n,h⟩
  m := D.m
  cuts := D.cuts.trans w.n
  h := D.h
  k := D.k
  zero := D.zero
  sep := D.sep
  top := D.top.trans w.J
  level := D.level
  indices := D.indices
  P := D.P
  Y := D.Y
  nonneg := D.nonneg
  exactFast := D.exactFast
  move := D.move
  word i hi x y hxy := by
    obtain ⟨n,p,e,hn,h⟩ := D.word i hi x y hxy
    exact ⟨n,p,e,hn.trans w.n,h⟩
  size i j := if h : j.val < L.L then D.size i ⟨j.val,h⟩ else H.ρ
  sizePos i hi j := by
    split
    · exact w.ρ.trans (D.sizePos i hi _)
    · exact le_rfl
  down i hi x hx := by
    obtain ⟨y,j,h,hp,hq⟩ := D.down i hi x hx
    exact ⟨y,j.castLE w.n,h,by simpa only [Fin.val_castLE,dite_eq_left j.isLt] using hp,hq⟩
  flat := D.flat

theorem Admissible.widen {Z A : Type} {p : Z → Price E} {step : Z → A → Z}
    {rec : A → S → ℝ} {l : List A} {u : Z} {H : Limits}
    (h : Admissible F p step rec L l u) (w : Wider L H) :
    Admissible F p step rec H l u := by
  intro pre a post he
  rcases h pre a post he with heq|⟨m,hm⟩
  · exact Or.inl heq
  · exact Or.inr ⟨m.widen w,hm⟩

end Iter
end SharpTailsProofs
