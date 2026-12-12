module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Truncating fast projections

Use the restored norm for the cutoff. The operator can amplify the discarded
part exponentially at that norm, even for a fixed reduced norm.
-/

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset Real

private theorem clip_end (m : ℕ) (X s d J θ u : ℝ) (w p y : Fin m → ℝ)
    (hX : 0 ≤ X) (hs : 0 ≤ s) (hd : d ≤ s)
    (hθ : 1 / 2 ≤ θ) (hu : u ≤ J * s + d / 1000)
    (hw : ∀ i, 0 ≤ w i) (hws : ∑ i, w i ≤ 1)
    (hp : ∀ i, 0 ≤ p i) (hy : ∀ i, |y i| ≤ exp (d / 40 * X)) :
    |exp (u * X) * ∑ i, w i * ((if p i ≤ 2 * (J + 2) * s then
      exp (-θ * p i * X) * y i else 0) - exp (-θ * p i * X) * y i)| ≤ exp (-s * X) := by
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, w i * exp (-s * X) := by
      refine sum_le_sum fun i _ => ?_
      split
      · rw [sub_self, mul_zero, mul_zero, abs_zero]
        exact mul_nonneg (hw i) (exp_pos _).le
      next hcut =>
        have hz : u + -θ * p i + d / 40 ≤ -s := by
          linarith only [hu, hd, hs, lt_of_not_ge hcut,
            mul_le_mul_of_nonneg_right hθ (hp i)]
        rw [zero_sub, mul_neg, mul_neg, abs_neg, abs_mul, abs_mul, abs_mul,
          abs_of_pos (exp_pos _), abs_of_nonneg (hw i), abs_of_pos (exp_pos _),
          mul_left_comm, ← mul_assoc (exp _) (exp _)]
        apply mul_le_mul_of_nonneg_left _ (hw i)
        apply (mul_le_mul_of_nonneg_left (hy i) (by positivity)).trans
        rw [← exp_add, ← exp_add, ← add_mul, ← add_mul]
        exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right hz hX)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (exp_pos _).le hws

/-- **Section 6, finite-range variant.** In the scaled two-term edge operator let
X be log pressure, s the restored norm, d = δT ≤ s, J an upper index bound and u, v
the two powers. At the two endpoints, p and q are nonnegative potentials, y and z
the test values at chosen minima. For nonnegative projection weights of total at most
one, discarding potentials above 2(J+2)s perturbs the operator by at most 2 exp(−sX).
The common unprojected term cancels. The range and power estimates are inputs. -/
theorem truncate_edge (m : ℕ) (X s d J θ u v : ℝ) (w p q y z : Fin m → ℝ)
    (hX : 0 ≤ X) (hs : 0 ≤ s) (hd : d ≤ s) (hθ : 1 / 2 ≤ θ)
    (hu : u ≤ J * s + d / 1000) (hv : v ≤ J * s + d / 1000)
    (hw : ∀ i, 0 ≤ w i) (hws : ∑ i, w i ≤ 1)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hy : ∀ i, |y i| ≤ exp (d / 40 * X)) (hz : ∀ i, |z i| ≤ exp (d / 40 * X)) :
    let change := fun (P Y : Fin m → ℝ) =>
      ∑ i, w i * ((if P i ≤ 2 * (J + 2) * s then exp (-θ * P i * X) * Y i
        else 0) - exp (-θ * P i * X) * Y i)
    |exp (u * X) * change p y - exp (v * X) * change q z| ≤ 2 * exp (-s * X) := by
  dsimp only
  rw [two_mul (exp (-s * X))]
  exact (abs_sub _ _).trans (add_le_add
    (clip_end m X s d J θ u w p y hX hs hd hθ hu hw hws hp hy)
    (clip_end m X s d J θ v w q z hX hs hd hθ hv hw hws hq hz))

/-- **Section 6, flat path.** If every endpoint value of a walk is drawn from S
and successive values differ by at most r, the endpoint difference costs at most
(card S − 1) r even when the number of steps is arbitrarily large. -/
theorem flat_walk (n : ℕ) (f : ℕ → ℝ) (S : Finset ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hf : ∀ k ≤ n, f k ∈ S) (hstep : ∀ k < n, |f k - f (k+1)| ≤ r) :
    |f 0 - f n| ≤ ((S.card : ℝ) - 1) * r := by
  classical
  induction n using Nat.strong_induction_on generalizing f S with
  | h n ih =>
    let k := Nat.findGreatest (fun j => f j = f 0) n
    have hk : k ≤ n := Nat.findGreatest_le _
    have he : f k = f 0 := Nat.findGreatest_spec (P := fun j => f j = f 0) (Nat.zero_le n) rfl
    have h0 := hf 0 (Nat.zero_le n)
    by_cases hkn : k = n
    · rw [← hkn, he, sub_self, abs_zero]
      apply mul_nonneg _ hr
      exact sub_nonneg.mpr (by exact_mod_cast card_pos.mpr ⟨f 0, h0⟩)
    have hrest := ih (n - (k+1)) (by omega) (fun j => f (k+1+j)) (S.erase (f 0))
      (by
        intro j hj
        refine mem_erase.mpr ⟨?_, hf _ (by omega)⟩
        exact Nat.findGreatest_is_greatest (P := fun i => f i = f 0) (n := n)
          (show k < k+1+j by omega) (by omega))
      (fun j hj => hstep (k+1+j) (by omega))
    rw [Nat.add_zero, Nat.add_sub_of_le (show k+1 ≤ n by omega)] at hrest
    have hfirst := hstep k (by omega)
    rw [he] at hfirst
    have hcard : ((S.erase (f 0)).card : ℝ) + 1 = S.card := by
      exact_mod_cast card_erase_add_one h0
    apply (abs_sub_le (f 0) (f (k+1)) (f n)).trans
    rw [← hcard]
    linarith only [hfirst, hrest]

/-- **Section 6, size of the clipped mixture.** At each of m cuts a retained
potential is a sum with natural multiplicities of L possible descent sizes, each
at least ρ > 0. If the cutoff B is below (N+1)ρ, a single finite set covers every
restored test value on the stock set S. Its size is polynomial in N and in the
sizes of A (rescaling factors) and V (input values), for fixed m and L.
Z is θ times log pressure, α the unprojected weight, w the projection weights.
The descent representation and input ranges are supplied. -/
theorem truncated_range {S : Type} (m L N : ℕ) (Z B ρ α : ℝ) (w : Fin m → ℝ)
    (A V : Finset ℝ) (a f : S → ℝ) (p y : S → Fin m → ℝ) (u : Fin m → Fin L → ℝ)
    (ha : ∀ t, a t ∈ A) (hf : ∀ t, f t ∈ V) (hy : ∀ t i, y t i ∈ V)
    (hρ : 0 < ρ) (hB : B < ((N : ℝ) + 1) * ρ) (hu : ∀ i j, ρ ≤ u i j)
    (hp : ∀ t i, p t i ≤ B → ∃ c : Fin L → ℕ, p t i = ∑ j, (c j : ℝ) * u i j) :
    ∃ R : Finset ℝ, R.card ≤ A.card * (V.card * ((N+1)^L * V.card + 1)^m) ∧
      ∀ t, a t * (α * f t + ∑ i, w i * (if p t i ≤ B then
        exp (-Z * p t i) * y t i else 0)) ∈ R := by
  classical
  let D := Option ((Fin L → Fin (N+1)) × ↥V)
  let decode : Fin m → D → ℝ := fun i code =>
    match code with
    | none => 0
    | some (c, b) => exp (-Z * ∑ j, ((c j).val : ℝ) * u i j) * b.val
  let eval : ↥A × ↥V × (Fin m → D) → ℝ := fun code =>
    code.1.val * (α * code.2.1.val + ∑ i, w i * decode i (code.2.2 i))
  refine ⟨univ.image eval, card_image_le.trans ?_, ?_⟩
  · simp [D, Fintype.card_prod, Fintype.card_option]
  intro t
  have hcode : ∀ i, ∃ d : D, decode i d =
      if p t i ≤ B then exp (-Z * p t i) * y t i else 0 := by
    intro i
    split
    next h =>
      obtain ⟨c, hc⟩ := hp t i h
      have hb : ∀ j, c j < N+1 := by
        intro j
        have hs : (c j : ℝ) * ρ < ((N : ℝ) + 1) * ρ := by
          apply lt_of_le_of_lt _ hB
          apply le_trans _ h
          rw [hc]
          apply le_trans (mul_le_mul_of_nonneg_left (hu i j) (Nat.cast_nonneg _))
          exact single_le_sum (f := fun k => (c k : ℝ) * u i k)
            (fun k _ => mul_nonneg (Nat.cast_nonneg _) (hρ.le.trans (hu i k))) (mem_univ j)
        exact_mod_cast (lt_of_mul_lt_mul_right hs hρ.le)
      refine ⟨some (fun j => ⟨c j, hb j⟩, ⟨y t i, hy t i⟩), ?_⟩
      rw [hc]
    · exact ⟨none, rfl⟩
  choose d hd using hcode
  refine mem_image.mpr ⟨(⟨a t, ha t⟩, ⟨f t, hf t⟩, d), mem_univ _, ?_⟩
  simp only [eval, hd]

end SharpTailsProofs
