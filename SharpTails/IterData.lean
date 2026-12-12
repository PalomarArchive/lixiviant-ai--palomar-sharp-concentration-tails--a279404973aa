module

public import SharpTails.Bounded
public import SharpTails.Restore
public import SharpTails.Projection

/-!
# Geometry used by the price induction

Powers and sizes in the input data are in the original price units. None of
the path, potential or cut data refer to a chosen pressure or to a test.
-/

@[expose] public section

noncomputable section

namespace SharpTailsProofs
namespace Iter

open Real Finset

/- Edges are occurrences carrying their source stock and target stock.
The occurrence type and stock set need not be finite. -/
structure Rows (S E : Type) where
  I : S → Finset E
  l : E → S
  r : E → S
  L : ℕ
  card : ∀ x, (I x).card ≤ L
  src : ∀ x e, e ∈ I x → l e = x
  enabled : ∀ e, e ∈ I (l e)

structure Price (E : Type) where
  size : ℝ
  nonneg : 0 ≤ size
  u : E → ℝ
  v : E → ℝ

variable {S E : Type}

/- A bounded terminal price interpreted on the actual graph of scored
transitions. The stock map allows the active subtype to depend on the graph. -/
structure Terminal (F : Rows S E) (z : Price E) (ε : ℝ) where
  d : ℕ
  R : (Fin d → ℕ) → (Fin d → ℕ) → ℝ → ℝ → ℝ → Prop
  V : Set ℝ
  hV : V.Finite
  scores : ∀ x y v h o, R x y v h o → v ∈ V
  lift : ∀ x y v h o, R x y v h o → ∀ r, R (x+r) (y+r) v h o
  back : ∀ x y v h o, R x y v h o →
    Relation.ReflTransGen (budgetStep R) (y,v+h,o) (x,v,0)
  strict : ∀ x y, Relation.ReflTransGen (budgetStep R) x y →
    y.1 = x.1 → y.2.2 < x.2.2 → y.2.1 < x.2.1
  C : ℕ
  hc : 1 ≤ C
  ret : ∀ a z v h o, R a z v h o → ∃ n ≤ C,
    Relation.ReflTransGen (matchedLink R) (z,v+h,0) (a,v,n)
  stock : S ≃ ↥(activeStocks R)
  edge : ∀ e, ∃ o, R (stock (F.l e)).val (stock (F.r e)).val (z.u e) (z.v e-z.u e) o
  full : ∀ x y a h o, R (stock x).val y a h o →
    ∃ e ∈ F.I x, (stock (F.r e)).val = y ∧ z.u e = a ∧ z.v e = a+h
  slack : ∀ x ∈ activeStocks R, ε * |bestBudget R x| ≤ 1

/- Constants for one finite sequence of moves and one input fractional type.
B and δ₀ may be fixed before the fractional type. -/
structure Limits where
  B : ℝ
  δ₀ : ℝ
  ρ : ℝ
  J : ℝ
  L : ℕ
  hB : 0 ≤ B
  hδ : 0 < δ₀
  hρ : 0 < ρ
  hJ : 0 ≤ J

/- A move from z (large) to t (reduced). b is the directional record.
The witness cycle and descending words use stock paths with these exact
edge labels. Both sets of lengths are bounded by L, as are the size of
the record list, number of cuts and number of possible descent steps.
A shorter descent list can be padded with copies of ρ. -/
structure Move (F : Rows S E) (z t : Price E) (b : S → ℝ) (L : Limits) where
  δ : ℝ
  gap : L.δ₀ ≤ δ
  unit : δ ≤ 1
  shrink : t.size ≤ z.size
  values : Finset ℝ
  cover : ∀ x, b x ∈ values
  rangeBound : values.card ≤ L.L
  bound : ∀ x, |b x| ≤ L.B
  v : E → ℝ
  v' : E → ℝ
  M : E → ℝ
  N : E → ℝ
  srcT : ∀ e, t.u e = M e + t.size * v e
  dstT : ∀ e, t.v e = N e + t.size * v' e
  srcZ : ∀ e, z.u e = M e + z.size * v e
  dstZ : ∀ e, z.v e = N e + z.size * v' e
  vpos : ∀ e, 0 ≤ v e
  small : ∀ e, |M e| ≤ δ*t.size/1000 ∧ |N e| ≤ δ*t.size/1000
  attain : ∀ x, ∃ (n c : ℕ) (p : ℕ → S) (e : ℕ → E) (A W : ℕ → ℝ),
    n ≤ L.L ∧ c < n ∧ p 0 = x ∧ p n = p c ∧ A 0 = 0 ∧ W 0 = 0 ∧
    A n ≤ A c - 1 ∧ W n = W c ∧
    ∀ i < n, F.l (e i) = p i ∧ F.r (e i) = p (i+1) ∧
      A (i+1) = A i + (N (e i)-M (e i)) ∧ W (i+1) = W i + (v' (e i)-v (e i)) ∧
      b x + W i ≤ v (e i) ∧ A i ≤ δ*t.size/1000
  m : ℕ
  cuts : m ≤ L.L
  h : ℕ → ℝ
  k : E → ℕ
  zero : h 0 = 0
  sep : ∀ i < m, h i + δ ≤ h (i+1)
  top : h m ≤ L.J
  level : ∀ e, k e ≤ m
  indices : ∀ e, (v e - b (F.l e) = h (k e) ∧ v' e - b (F.r e) = h (k e)) ∨
    (k e = 0 ∧ (v e - b (F.l e) = 0 ∨ v e - b (F.l e) ≤ -δ) ∧
      (v' e - b (F.r e) = 0 ∨ v' e - b (F.r e) ≤ -δ))
  P : S → ℕ → ℝ
  Y : S → ℕ → S
  nonneg : ∀ x i, i < m → 0 ≤ P x i
  exactFast : ∀ e i, i < k e →
    P (F.r e) i - P (F.l e) i = N e - M e ∧ Y (F.r e) i = Y (F.l e) i
  move : ℕ → S → S → Prop
  word : ∀ i < m, ∀ x y, move i x y → ∃ (n : ℕ) (p : ℕ → S) (e : ℕ → E),
    n ≤ L.L ∧ p 0 = x ∧ p n = y ∧
    ∀ j < n, F.l (e j) = p j ∧ F.r (e j) = p (j+1) ∧
      i < k (e j) ∧ P (p j) i - P x i ≤ δ*t.size/1000
  size : ℕ → Fin L.L → ℝ
  sizePos : ∀ i < m, ∀ j, L.ρ ≤ size i j
  down : ∀ i < m, ∀ x, 0 < P x i → ∃ y j, move i x y ∧
    P x i - P y i = size i j ∧ Y y i = Y x i
  flat : ∀ i < m, ∀ x, P x i = 0 → ∃ (n : ℕ) (p : ℕ → S), p 0 = x ∧ p n = Y x i ∧
    (∀ j ≤ n, P (p j) i = 0) ∧ (∀ j < n, move i (p j) (p (j+1)))

def drift (F : Rows S E) (z : Price E) (X θ : ℝ) (g : S → ℝ) (e : E) :=
  exp ((X-θ*X)*z.u e + θ*X*z.v e) * g (F.r e) - exp (X*z.u e) * g (F.l e)

def FiniteValues (g : S → ℝ) (A : ℝ) : Prop :=
  ∃ V : Finset ℝ, (V.card : ℝ) ≤ exp A ∧ ∀ x, g x ∈ V

structure Test (F : Rows S E) (z : Price E) (X θ η K C : ℝ) (B g : S → ℝ) : Prop where
  pos : ∀ x, 0 < g x
  finite : FiniteValues g (C * (1+z.size))
  individual : ∀ e, |drift F z X θ g e| ≤ exp (B (F.l e) + K*X)
  row : ∀ x (c : E → ℝ), (∀ e ∈ F.I x, exp (-η*X) ≤ c e ∧ c e ≤ exp (η*X)) →
    (∑ e ∈ F.I x, c e * drift F z X θ g e) ≤ -exp (B x - K*X)

end Iter
end SharpTailsProofs
