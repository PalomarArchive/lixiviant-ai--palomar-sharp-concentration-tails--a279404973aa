module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset Real

/-- Row (M) at stock l for edges (a,i) → (b,j), log pressure X and w = θX.
The sum can include every label since unavailable inputs give a zero falling factorial. -/
def factorialRow {d E : Type} [Fintype d] (edges : (d → ℕ) → Finset E)
    (a b : E → d → ℕ) (i j : E → ℕ) (X w : ℝ) (k : E → ℝ) (l : d → ℕ)
    (h : (d → ℕ) → ℝ) : ℝ :=
  ∑ e ∈ edges l, k e * (∏ t, ((l t).descFactorial (a e t) : ℝ)) * exp (X * i e) *
    (exp (w * ((j e : ℝ) - i e)) * h (l - a e + b e) - h l)

/-- The local drift before multiplication by the price weight exp(w A(l)).
The score increment on an enabled edge is the price paired with b(e) minus a(e)
when A is affine of that slope. The falling factorial is evaluated at the actual stock. -/
def priceRow {d E : Type} [Fintype d] (edges : (d → ℕ) → Finset E)
    (a b : E → d → ℕ) (i j : E → ℕ) (X w : ℝ) (k : E → ℝ) (l : d → ℕ)
    (A g : (d → ℕ) → ℝ) : ℝ :=
  ∑ e ∈ edges l, k e * (∏ t, ((l t).descFactorial (a e t) : ℝ)) * exp (X * i e) *
    (exp (w * ((j e : ℝ) - i e + (A (l - a e + b e) - A l))) * g (l - a e + b e) - g l)

private theorem half_budget (N : ℕ) :
    ∑ j ∈ range N, (1 / 2 : ℝ) ^ (j + 1) = 1 - (1 / 2 : ℝ) ^ N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, pow_succ]
    ring

private theorem shell_budget {P : Type} [Fintype P] (n : P → ℕ) (c : ℝ)
    (hc : ∀ j : ℕ, ((univ.filter (fun z => n z = j)).card : ℝ) ≤ exp ((j + 1 : ℝ) * c)) :
    ∑ z, exp (-((n z : ℝ) + 1) * (c + log 2)) ≤ 1 := by
  let N := univ.sup n + 1
  have hf : ∀ z ∈ (univ : Finset P), n z ∈ range N := by
    intro z hz
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := n) hz))
  rw [← sum_fiberwise_of_maps_to' hf (fun j => exp (-((j : ℝ) + 1) * (c + log 2)))]
  calc
    _ ≤ ∑ j ∈ range N, (1 / 2 : ℝ) ^ (j + 1) := by
      refine sum_le_sum fun j _ => ?_
      rw [sum_const, nsmul_eq_mul]
      apply le_trans (mul_le_mul_of_nonneg_right (hc j) (exp_pos _).le)
      rw [← exp_add, show (j + 1 : ℝ) * c + -((j : ℝ) + 1) * (c + log 2) =
        ((j + 1 : ℕ) : ℝ) * (-log 2) by push_cast; ring,
        exp_nat_mul, exp_neg, exp_log (by norm_num : (0 : ℝ) < 2), one_div]
    _ ≤ 1 := by rw [half_budget]; exact sub_le_self _ (by positivity)

private theorem glue_sum {P : Type} [Fintype P] (m : P) (A D : P → ℝ)
    (n : P → ℕ) (w B c μ X L : ℝ) (hw : 0 ≤ w) (hB : 0 < B)
    (hc : 0 ≤ c) (hμ : 0 ≤ μ) (hX : 3 * (μ + c + log 2) ≤ w * X)
    (hL : 3 * (μ + c + log 2) ≤ w * L)
    (hcount : ∀ j : ℕ, ((univ.filter (fun z => n z = j)).card : ℝ) ≤ exp ((j + 1 : ℝ) * c))
    (hgap : ∀ z, L * ((n z : ℝ) - 1) ≤ A m - A z)
    (hsave : D m ≤ -B)
    (hnear : ∀ z, A m - A z ≤ X → D z ≤ 0)
    (hfar : ∀ z, X < A m - A z → D z ≤ exp (((n z : ℝ) + 1) * μ) * B) :
    ∑ z, exp (w * A z) * D z ≤ 0 := by
  classical
  let G := exp (w * A m) * B
  have hG : 0 ≤ G := mul_nonneg (exp_pos _).le hB.le
  have hC : 0 ≤ μ + c + log 2 := by positivity
  calc
    _ ≤ ∑ z, (G * exp (-((n z : ℝ) + 1) * (c + log 2)) +
        if m = z then -G else 0) := by
      refine sum_le_sum fun z _ => ?_
      by_cases hm : m = z
      · subst z
        rw [ite_eq_left rfl]
        apply le_trans (mul_le_mul_of_nonneg_left hsave (exp_pos _).le)
        rw [mul_neg]
        exact le_add_of_nonneg_left (mul_nonneg hG (exp_pos _).le)
      rw [ite_eq_right hm, add_zero]
      rcases le_or_gt (A m - A z) X with h | h
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (hnear z h))
          (mul_nonneg hG (exp_pos _).le)
      have hcost : ((n z : ℝ) + 1) * (μ + c + log 2) ≤ w * (A m - A z) := by
        by_cases hn : (n z : ℝ) ≤ 2
        · exact (mul_le_mul_of_nonneg_right (by linarith : (n z : ℝ) + 1 ≤ 3) hC).trans
            (hX.trans (mul_le_mul_of_nonneg_left h.le hw))
        calc
          _ ≤ ((n z : ℝ) - 1) * (3 * (μ + c + log 2)) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (by linarith) hC
          _ ≤ ((n z : ℝ) - 1) * (w * L) := mul_le_mul_of_nonneg_left hL (by linarith)
          _ = w * (L * ((n z : ℝ) - 1)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hgap z) hw
      apply le_trans (mul_le_mul_of_nonneg_left (hfar z h) (exp_pos _).le)
      dsimp only [G]
      rw [← mul_assoc, mul_right_comm (exp (w * A m)) B, ← exp_add, ← exp_add]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) hB.le
    _ ≤ 0 := by
      rw [sum_add_distrib, ← mul_sum, sum_ite_eq, ite_eq_left (mem_univ m)]
      rw [← sub_eq_add_neg]
      exact sub_nonpos.mpr (mul_le_of_le_one_right hG (shell_budget n c hcount))

private theorem priceRow_eq {d E : Type} [Fintype d] (edges : (d → ℕ) → Finset E)
    (a b : E → d → ℕ) (i j : E → ℕ) (X w : ℝ) (k : E → ℝ) (l : d → ℕ)
    (A g : (d → ℕ) → ℝ) :
    factorialRow edges a b i j X w k l (fun y => exp (w * A y) * g y) =
      exp (w * A l) * priceRow edges a b i j X w k l A g := by
  unfold factorialRow priceRow
  rw [mul_sum]
  refine sum_congr rfl fun e _ => ?_
  have hadd : exp (w * A l) *
      exp (w * ((j e : ℝ) - i e + (A (l - a e + b e) - A l))) =
      exp (w * ((j e : ℝ) - i e)) * exp (w * A (l - a e + b e)) := by
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  rw [mul_left_comm (exp (w * A l)), mul_sub (exp (w * A l)), ← mul_assoc (exp (w * A l)), hadd]
  rw [mul_assoc (exp (w * ((j e : ℝ) - i e)))]

/-- **Section 7, perturbation of the price score.** Let m maximize the original
scores and let r win after adding L times a signed coordinate u to the scores.
If r gains at most one in that coordinate over m, the original deficit of z
is at least L times its signed displacement from m minus L. In the application
u is a coordinate of largest discrepancy signed in favor of z. -/
theorem price_gap {P : Type} (A u : P → ℝ) (m r z : P) (L : ℝ)
    (hL : 0 ≤ L) (hmax : A r ≤ A m)
    (hpert : A z + L * u z ≤ A r + L * u r)
    (hfit : u r - u m ≤ 1) :
    L * (u z - u m - 1) ≤ A m - A z := by
  linarith [mul_le_mul_of_nonneg_left hfit hL]

/-- **Theorem 3.1, Section 7, conditional gluing step.** On a set of stocks S take a
finite family of positive local tests g with scores A. At each stock m selects a
maximizing price. Its drift before weighting saves at least B, every price within X
of the best has nonpositive drift, and a farther price in shell n costs at most
B times exp((n+1) times μ). At most exp((n+1) times c) labels lie in shell n.
Given the stated lower bounds on score gaps and on wX and wL, one positive test
works simultaneously for every allowed coefficient row at every stock in S.
Here X is log pressure, w is theta times X and L is half the padding.
Construction of the price family and the local estimates are separate inputs. -/
theorem glue_factorial {d E P : Type} [Fintype d] [Fintype P]
    (edges : (d → ℕ) → Finset E) (a b : E → d → ℕ) (i j : E → ℕ)
    (S : Set (d → ℕ)) (rows : (d → ℕ) → Set (E → ℝ))
    (A g : P → (d → ℕ) → ℝ) (m : (d → ℕ) → P) (B : (d → ℕ) → ℝ)
    (n : (d → ℕ) → P → ℕ) (X w L c μ : ℝ)
    (hw : 0 ≤ w) (hc : 0 ≤ c) (hμ : 0 ≤ μ)
    (hX : 3 * (μ + c + log 2) ≤ w * X) (hL : 3 * (μ + c + log 2) ≤ w * L)
    (hg : ∀ l ∈ S, ∀ z, 0 < g z l) (hB : ∀ l ∈ S, 0 < B l)
    (hcount : ∀ l ∈ S, ∀ t : ℕ,
      ((univ.filter (fun z => n l z = t)).card : ℝ) ≤ exp ((t + 1 : ℝ) * c))
    (hgap : ∀ l ∈ S, ∀ z, L * ((n l z : ℝ) - 1) ≤ A (m l) l - A z l)
    (hsave : ∀ l ∈ S, ∀ k ∈ rows l,
      priceRow edges a b i j X w k l (A (m l)) (g (m l)) ≤ -B l)
    (hnear : ∀ l ∈ S, ∀ k ∈ rows l, ∀ z, A (m l) l - A z l ≤ X →
      priceRow edges a b i j X w k l (A z) (g z) ≤ 0)
    (hfar : ∀ l ∈ S, ∀ k ∈ rows l, ∀ z, X < A (m l) l - A z l →
      priceRow edges a b i j X w k l (A z) (g z) ≤ exp (((n l z : ℝ) + 1) * μ) * B l) :
    ∃ h : (d → ℕ) → ℝ, (∀ l ∈ S, 0 < h l) ∧
      ∀ l ∈ S, ∀ k ∈ rows l, factorialRow edges a b i j X w k l h ≤ 0 := by
  refine ⟨fun l => ∑ z, exp (w * A z l) * g z l, ?_, ?_⟩
  · intro l hl
    exact sum_pos (fun z _ => mul_pos (exp_pos _) (hg l hl z)) ⟨m l, mem_univ _⟩
  intro l hl k hk
  have h := glue_sum (m l) (fun z => A z l)
    (fun z => priceRow edges a b i j X w k l (A z) (g z))
    (n l) w (B l) c μ X L hw (hB l hl) hc hμ hX hL (hcount l hl) (hgap l hl)
    (hsave l hl k hk) (hnear l hl k hk) (hfar l hl k hk)
  simp_rw [← priceRow_eq] at h
  unfold factorialRow at h ⊢
  rw [sum_comm] at h
  simpa only [mul_sum, mul_sub, sum_sub_distrib] using h

private theorem falling_one (l p : ℕ) (Z r : ℝ) (hr : 0 ≤ r)
    (hp : (p : ℝ) + 1 ≤ exp r) (hfit : |log (l + 1 : ℝ) - Z| ≤ r)
    (a : ℕ) (ha : a ≤ l) (hap : a ≤ p) :
    exp (a * (Z - 2*r)) ≤ (l.descFactorial a : ℝ) ∧
    (l.descFactorial a : ℝ) ≤ exp (a * (Z + 2*r)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    obtain ⟨hlo, hhi⟩ := ih (by omega) (by omega)
    have ha' : (a : ℝ) + 1 ≤ l := by exact_mod_cast ha
    have hap' : (a : ℝ) + 1 ≤ p := by exact_mod_cast hap
    have h1 : exp (Z - 2*r) ≤ (l : ℝ) - a := by
      apply le_of_mul_le_mul_right _ (exp_pos r)
      rw [← exp_add]
      calc
        _ ≤ exp (log (l + 1 : ℝ)) := exp_le_exp.mpr (by linarith [(abs_le.mp hfit).1])
        _ = (l : ℝ) + 1 := exp_log (by positivity)
        _ ≤ ((l : ℝ) - a) * (p + 1 : ℝ) := by
          nlinarith [mul_nonneg (show 0 ≤ (l : ℝ) - a - 1 by linarith) (Nat.cast_nonneg (α := ℝ) p)]
        _ ≤ _ := mul_le_mul_of_nonneg_left hp (by linarith)
    have h2 : (l : ℝ) - a ≤ exp (Z + 2*r) := by
      calc
        _ ≤ exp (log (l + 1 : ℝ)) := by rw [exp_log (by positivity)]; linarith
        _ ≤ _ := exp_le_exp.mpr (by linarith [(abs_le.mp hfit).2])
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_succ,
      add_mul, add_mul, one_mul, one_mul, exp_add, exp_add, mul_comm ((l : ℝ) - a)]
    exact ⟨mul_le_mul hlo h1 (exp_pos _).le (by positivity),
      mul_le_mul hhi h2 (by linarith) (exp_pos _).le⟩

/-- **Section 7, coefficient fit.** For an enabled source a of total degree p,
suppose each log count log(l+1) differs from the scaled price Z by at most r,
p+1 is at most exp(r), and the coefficient k lies between exp(-r) and exp(r).
Then the logarithmic error in replacing k times the falling factorial by exp(a·Z)
is at most (2p+1)r, including at zero counts in unused coordinates. Here Z is
the price vector multiplied by log pressure. -/
theorem factorial_fit {d : Type} [Fintype d] (l a : d → ℕ) (p : ℕ)
    (Z : d → ℝ) (r k : ℝ) (ha : ∀ t, a t ≤ l t) (htot : ∑ t, a t = p)
    (hr : 0 ≤ r) (hp : (p : ℝ) + 1 ≤ exp r)
    (hfit : ∀ t, |log (l t + 1 : ℝ) - Z t| ≤ r) (hk : exp (-r) ≤ k ∧ k ≤ exp r) :
    exp (-((2 * p + 1 : ℝ) * r)) ≤
      k * (∏ t, ((l t).descFactorial (a t) : ℝ)) / exp (∑ t, a t * Z t) ∧
    k * (∏ t, ((l t).descFactorial (a t) : ℝ)) / exp (∑ t, a t * Z t) ≤
      exp ((2 * p + 1 : ℝ) * r) := by
  have h t := falling_one (l t) p (Z t) r hr hp (hfit t) (a t) (ha t)
    (htot ▸ single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ t))
  have hsum : ∑ t, (a t : ℝ) = p := by exact_mod_cast htot
  rw [le_div_iff₀ (exp_pos _), div_le_iff₀ (exp_pos _)]
  constructor
  · have ht := prod_le_prod₀ (s := univ) (fun t _ => (exp_pos _).le) (fun t _ => (h t).1)
    apply le_trans _ (mul_le_mul hk.1 ht (by positivity) (le_trans (exp_pos _).le hk.1))
    rw [← exp_sum, ← exp_add, ← exp_add]
    apply exp_le_exp.mpr
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hsum]
    linarith
  · have ht := prod_le_prod₀ (s := univ) (fun t _ => Nat.cast_nonneg _) (fun t _ => (h t).2)
    apply le_trans (mul_le_mul hk.2 ht (by positivity) (exp_pos _).le)
    rw [← exp_sum, ← exp_add, ← exp_add]
    apply exp_le_exp.mpr
    simp_rw [mul_add, sum_add_distrib, ← sum_mul, hsum]
    linarith

end SharpTailsProofs
