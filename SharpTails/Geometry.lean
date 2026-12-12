module

public import SharpTails.Cone
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset Filter Topology Module

variable {d : ℕ}

abbrev Price (d : ℕ) := {z : Fin d → ℝ // ∀ i, 0 ≤ z i}

def weight (z : Price d) : ℝ := ∑ i, z.val i

def priceDist (x y : Price d) : ℝ := ∑ i, |x.val i - y.val i|

def unitPrices (d : ℕ) : Set (Fin d → ℝ) := {v | (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1}

theorem compact_prices (d : ℕ) : IsCompact (unitPrices d) := by
  have h : IsClosed (unitPrices d) := (isClosed_le continuous_const continuous_id).inter
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  refine (isCompact_Icc (a := (0 : Fin d → ℝ)) (b := 1)).of_isClosed_subset h ?_
  intro x hx
  refine ⟨hx.1,fun i => ?_⟩
  exact (single_le_sum (f := x) (fun j _ => hx.1 j) (mem_univ i)).trans_eq hx.2

structure Axis (d : ℕ) where
  q : Fin d → ℚ
  D : ℕ
  pos : 0 < D
  unit : (fun i => (q i : ℝ)) ∈ unitPrices d
  width : ∀ i, q i ≠ 0 → 1 ≤ (D : ℝ) * q i

def Axis.dir (a : Axis d) (i : Fin d) : ℝ := a.q i

def residual (a : Axis d) (z : Price d) : ℝ :=
  ∑ i, |z.val i - weight z * a.dir i|

def reducedSize (T : ℕ) (a : Axis d) (z : Price d) : ℝ :=
  min (weight z) (max T (a.D * residual a z))

theorem weight_nonneg (z : Price d) : 0 ≤ weight z := sum_nonneg fun i _ => z.property i

theorem size_le (T : ℕ) (a : Axis d) (z : Price d) : reducedSize T a z ≤ weight z :=
  min_le_left _ _

def reduce (T : ℕ) (z : Price d) (a : Axis d) : Price d :=
  ⟨fun i => z.val i - (weight z - reducedSize T a z) * a.dir i, by
    intro i
    by_cases hi : a.q i = 0
    · simpa [Axis.dir,hi] using z.property i
    by_cases e : reducedSize T a z = weight z
    · simpa [e] using z.property i
    have h := (size_le T a z).lt_of_ne e
    have h1 : (a.D:ℝ) * residual a z ≤ reducedSize T a z := by
      unfold reducedSize at *
      rw [min_eq_right (by grind : max (T:ℝ) (a.D * residual a z) ≤ weight z)]
      exact le_max_right _ _
    have h2 : |z.val i - weight z * a.dir i| ≤ residual a z :=
      single_le_sum (f := fun j => |z.val j - weight z * a.dir j|)
        (fun j _ => abs_nonneg _) (mem_univ i)
    have h3 : 1 ≤ (a.D:ℝ) * a.dir i := a.width i hi
    have h4 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ a.dir i from a.unit.1 i)
    have h5 := mul_le_mul_of_nonneg_left h3 ((abs_nonneg _).trans h2)
    linarith [neg_le_abs (z.val i - weight z * a.dir i)]⟩

theorem reduce_weight (T : ℕ) (z : Price d) (a : Axis d) :
    weight (reduce T z a) = reducedSize T a z := by
  have h : ∑ i, a.dir i = 1 := a.unit.2
  change ∑ i, (z.val i - (weight z - reducedSize T a z) * a.dir i) = _
  rw [sum_sub_distrib, ← mul_sum,h, mul_one]
  change weight z - _ = _
  ring

theorem reduce_eq (T : ℕ) (z : Price d) (a : Axis d)
    (h : reducedSize T a z = weight z) : reduce T z a = z := by
  ext i
  simp [reduce,h]

theorem residual_eq (T : ℕ) (z : Price d) (a : Axis d) :
    residual a (reduce T z a) = residual a z := by
  unfold residual
  rw [reduce_weight]
  apply sum_congr rfl
  intro i _
  congr 1
  change z.val i - (weight z - reducedSize T a z) * a.dir i - _ = _
  ring

theorem weight_lip (x y : Price d) : |weight x - weight y| ≤ priceDist x y := by
  unfold weight priceDist
  rw [← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

private theorem displaced (x y : Price d) (a : Axis d) (r t : ℝ) :
    ∑ i, |(x.val i - r * a.dir i) - (y.val i - t * a.dir i)| ≤
      priceDist x y + |r-t| := by
  have h : ∑ i, a.dir i = 1 := a.unit.2
  calc
    _ ≤ ∑ i, (|x.val i-y.val i| + |r-t| * a.dir i) := by
      refine sum_le_sum fun i _ => ?_
      rw [show x.val i - r * a.dir i - (y.val i - t * a.dir i) =
        (x.val i-y.val i) - (r-t)*a.dir i by ring]
      exact (abs_sub _ _).trans_eq (by rw [abs_mul,abs_of_nonneg (show 0 ≤ a.dir i from a.unit.1 i)])
    _ = _ := by rw [sum_add_distrib,← mul_sum,h,mul_one]; rfl

theorem reduce_lip (T : ℕ) (a : Axis d) (x y : Price d) :
    priceDist (reduce T x a) (reduce T y a) ≤ (3+2*(a.D:ℝ)) * priceDist x y := by
  have hw := weight_lip x y
  have hn := (abs_nonneg _).trans hw
  have hr : |residual a x - residual a y| ≤ 2*priceDist x y := by
    unfold residual
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    refine le_trans (sum_le_sum fun i _ => abs_abs_sub_abs_le _ _) ?_
    exact (displaced x y a (weight x) (weight y)).trans (by linarith)
  have ht : |reducedSize T a x - reducedSize T a y| ≤ (1+2*(a.D:ℝ))*priceDist x y := by
    apply (abs_min_sub_min_le_max _ _ _ _).trans
    have hp : 0 ≤ (a.D:ℝ) := by positivity
    apply max_le (by nlinarith)
    apply (abs_max_sub_max_le_max _ _ _ _).trans
    rw [sub_self,abs_zero,← mul_sub,abs_mul,abs_of_nonneg hp]
    exact max_le (by positivity) (by nlinarith)
  apply (displaced x y a (weight x - reducedSize T a x) (weight y - reducedSize T a y)).trans
  rw [show weight x - reducedSize T a x - (weight y - reducedSize T a y) =
    weight x-weight y-(reducedSize T a x-reducedSize T a y) by ring]
  linarith [abs_sub (weight x-weight y) (reducedSize T a x-reducedSize T a y)]

end SharpTailsProofs
