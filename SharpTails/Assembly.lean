module

public import SharpTails.Selection

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset Real

/-- Affine score with price vector Z. The offset C includes any contribution
from padding that does not depend on the hidden stock. -/
def affineScore {d : Type} [Fintype d] (C : ℝ) (Z : d → ℝ) (l : d → ℕ) : ℝ :=
  C + ∑ t, (l t : ℝ) * Z t

/-- The edge drift in the price estimate at log pressure X and tilt w = theta times X.
The source power u and destination power v include the output coordinate. -/
def reducedDrift {d E : Type} [Fintype d] (a b : E → d → ℕ) (i j : E → ℕ)
    (X w : ℝ) (Z : d → ℝ) (g : (d → ℕ) → ℝ) (l : d → ℕ) (e : E) : ℝ :=
  let u := i e + ∑ t, (a e t : ℝ) * Z t
  let v := j e + ∑ t, (b e t : ℝ) * Z t
  exp ((X-w)*u + w*v) * g (l - a e + b e) - exp (X*u) * g l

private def multiplier {d : Type} [Fintype d] (l a : d → ℕ) (Z : d → ℝ)
    (X k : ℝ) : ℝ :=
  k * (∏ t, ((l t).descFactorial (a t) : ℝ)) / exp (∑ t, a t * (X * Z t))

private theorem price_identity {d E : Type} [Fintype d] (edges : (d → ℕ) → Finset E)
    (a b : E → d → ℕ) (i j : E → ℕ) (X w : ℝ) (k : E → ℝ) (l : d → ℕ)
    (C : ℝ) (Z : d → ℝ) (g : (d → ℕ) → ℝ) (legal : ∀ e ∈ edges l, a e ≤ l) :
    priceRow edges a b i j X w k l (affineScore C Z) g =
      ∑ e ∈ edges l, multiplier l (a e) Z X (k e) * reducedDrift a b i j X w Z g l e := by
  refine sum_congr rfl fun e he => ?_
  let u := ∑ t, (a e t : ℝ) * Z t
  let v := ∑ t, (b e t : ℝ) * Z t
  have hdiff : affineScore C Z (l - a e + b e) - affineScore C Z l = v - u := by
    have h (t : d) : ((l - a e + b e) t : ℝ) =
        (l t : ℝ) - a e t + b e t := by
      rw [Pi.add_apply, Pi.sub_apply, Nat.cast_add, Nat.cast_sub (legal e he t)]
    unfold affineScore
    simp_rw [h, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]
    dsimp only [u, v]
    ring
  have hx : ∑ t, a e t * (X * Z t) = X * u := by
    dsimp only [u]
    rw [mul_sum]
    exact sum_congr rfl fun t _ => mul_left_comm _ _ _
  have ht : reducedDrift a b i j X w Z g l e =
      exp (X*u) * (exp (X*i e) * (exp (w * ((j e : ℝ) - i e + (v-u))) *
        g (l - a e + b e) - g l)) := by
    dsimp only [reducedDrift]
    rw [mul_sub, mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    dsimp only [u,v]
    simp only [← exp_add]
    ring_nf
  rw [hdiff, ht, multiplier, hx, ← mul_assoc, div_mul_cancel₀ _ (exp_pos _).ne', mul_assoc]

private theorem far_total {E : Type} (T : Finset E) (c D : E → ℝ)
    (p n : ℕ) (X K F Fm : ℝ) (hX : 0 ≤ X) (hK : 0 ≤ K)
    (hcard : (T.card : ℝ) ≤ exp X)
    (hcoeff : ∀ e ∈ T, 0 ≤ c e ∧ c e ≤ exp ((2*p+1 : ℝ) * (2*((n+1 : ℝ)*X))))
    (habs : ∀ e ∈ T, |D e| ≤ exp (F+K*X)) (hlip : F - Fm ≤ K * X * (n+1 : ℝ)) :
    ∑ e ∈ T, c e * D e ≤
      exp ((n+1 : ℝ) * ((2*(2*p+1 : ℝ)+3*K+1)*X)) * exp (Fm-K*X) := by
  let r := (2*p+1 : ℝ) * (2*((n+1 : ℝ)*X))
  calc
    _ ≤ ∑ _e ∈ T, exp r * exp (F+K*X) := by
      refine sum_le_sum fun e he => ?_
      obtain ⟨hpos, hi⟩ := hcoeff e he
      exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (habs e he)) hpos).trans
        (mul_le_mul_of_nonneg_right hi (exp_pos _).le)
    _ ≤ exp X * (exp r * exp (F+K*X)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ _ := by
      simp only [← exp_add, exp_le_exp, r]
      linarith [show 0 ≤ (n : ℝ) * X by positivity, show 0 ≤ (n : ℝ) * K * X by positivity]

/-- **Theorem 3.1, assembly from the two local lemmas.** On S every enabled
source has degree p. Supply the fitted finite affine family from Section 7
and the signed and absolute price estimates of Lemma 5.1 with log drift scale F,
Lipschitz in price. Here X is log pressure, w is theta times X, and the coefficient
box is exp(±r). Under the explicit size conditions, one positive test satisfies
(M) simultaneously for all rows in that box. The cutoffs involve the cube
multiplicity M but neither the total stock nor the size of the price family.
Existence of the fitted family and the price estimates remain inputs. -/
theorem factorial_test_of_prices {d E P : Type} [Fintype d] [Fintype P]
    [Nonempty d] [Nonempty P]
    (edges : (d → ℕ) → Finset E) (a b : E → d → ℕ) (i j : E → ℕ)
    (S : Set (d → ℕ)) (Z : P → d → ℝ) (C η : P → ℝ) (F : P → (d → ℕ) → ℝ)
    (M p : ℕ) (X w L K r : ℝ)
    (hX : 2 ≤ X) (hw : 0 ≤ w) (hL : X ≤ L) (hK : 0 ≤ K) (hr : 0 ≤ r)
    (hp : (p : ℝ) + 1 ≤ 2*L)
    (hη : ∀ z, η z ≤ 1/4) (hpad : ∀ z, 2*L ≤ exp (η z * X))
    (hcoef : ∀ z, r ≤ 2 * (η z * X))
    (hsize : 3 * ((2*(2*p+1 : ℝ)+3*K+1)*X + (M + 2*(Fintype.card d : ℝ)) + log 2) ≤ w*X)
    (hcard : ∀ l ∈ S, ((edges l).card : ℝ) ≤ exp X)
    (hsource : ∀ l ∈ S, ∀ e ∈ edges l, a e ≤ l ∧ ∑ t, a e t = p)
    (fit : fittedPrices S (fun z => affineScore (C z) (Z z)) Z η M X L)
    (hlip : ∀ l ∈ S, ∀ z u, ∀ D : ℝ, (∀ t, |Z z t - Z u t| ≤ D) →
      F z l - F u l ≤ K * X * D)
    (hlocal : ∀ z, ∃ g : (d → ℕ) → ℝ, ∀ l ∈ S, 0 < g l ∧
      (∀ e ∈ edges l, |reducedDrift a b i j X w (Z z) g l e| ≤ exp (F z l + K*X)) ∧
      ∀ c : E → ℝ, (∀ e ∈ edges l, exp (-((2*p+1 : ℝ) * (2 * (η z * X)))) ≤ c e ∧
        c e ≤ exp ((2*p+1 : ℝ) * (2 * (η z * X)))) →
        ∑ e ∈ edges l, c e * reducedDrift a b i j X w (Z z) g l e ≤ -exp (F z l - K*X)) :
    ∃ h : (d → ℕ) → ℝ, (∀ l ∈ S, 0 < h l) ∧
      ∀ l ∈ S, ∀ k : E → ℝ, (∀ e ∈ edges l, exp (-r) ≤ k e ∧ k e ≤ exp r) →
        factorialRow edges a b i j X w k l h ≤ 0 := by
  obtain ⟨m, n, geom⟩ := selection_bounds fit hX (by linarith) hη hpad
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice hlocal
  let A (z : P) := affineScore (C z) (Z z)
  let rows (l : d → ℕ) := {k : E → ℝ | ∀ e ∈ edges l, exp (-r) ≤ k e ∧ k e ≤ exp r}
  have hpos : 0 ≤ X := by linarith
  have near (l : d → ℕ) (hl : l ∈ S) (k : E → ℝ) (hk : k ∈ rows l) (z : P)
      (hz : A (m l) l - A z l ≤ X) :
      priceRow edges a b i j X w k l (A z) (g z) ≤ -exp (F z l - K*X) := by
    rw [price_identity edges a b i j X w k l (C z) (Z z) (g z) (fun e he => (hsource l hl e he).1)]
    apply (hg z l hl).2.2
    intro e he
    obtain ⟨ha, ht⟩ := hsource l hl e he
    have hs := hcoef z
    have hx : (p : ℝ) + 1 ≤ exp (2 * (η z * X)) :=
      (hp.trans (hpad z)).trans (exp_le_exp.mpr (by linarith))
    exact factorial_fit l (a e) p (fun t => X * Z z t) _ (k e) ha ht (hr.trans hs) hx
      ((geom l hl).2.2.2.2 z hz)
      ⟨(exp_le_exp.mpr (neg_le_neg hs)).trans (hk e he).1,
        (hk e he).2.trans (exp_le_exp.mpr hs)⟩
  have hfar (l : d → ℕ) (hl : l ∈ S) (k : E → ℝ) (hk : k ∈ rows l) (z : P) :
      priceRow edges a b i j X w k l (A z) (g z) ≤
        exp ((n l z + 1 : ℝ) * ((2*(2*p+1 : ℝ)+3*K+1)*X)) * exp (F (m l) l - K*X) := by
    rw [price_identity edges a b i j X w k l (C z) (Z z) (g z) (fun e he => (hsource l hl e he).1)]
    refine far_total (edges l) _ _ p (n l z) X K (F z l) (F (m l) l) hpos hK
      (hcard l hl) ?_ (hg z l hl).2.1 (hlip l hl z (m l) _ (fun t => ((geom l hl).2.1 z t).le))
    intro e he
    obtain ⟨ha, ht⟩ := hsource l hl e he
    have hcmp : 2 * (η (m l) * X) ≤ X := by nlinarith [hη (m l)]
    have hdist : X ≤ ((n l z : ℝ) + 1) * X := by
      linarith [show 0 ≤ (n l z : ℝ) * X by positivity]
    have hs : r ≤ 2 * (((n l z : ℝ) + 1) * X) := by linarith [hcoef (m l)]
    have hx : (p : ℝ) + 1 ≤ exp (2 * (((n l z : ℝ) + 1) * X)) :=
      (hp.trans (hpad (m l))).trans (exp_le_exp.mpr (by linarith))
    have hf (t : d) : |log (l t + 1 : ℝ) - X * Z z t| ≤ 2 * (((n l z : ℝ) + 1) * X) := by
      have h₁ := (geom l hl).2.2.2.2 (m l) (by rw [sub_self]; exact hpos) t
      have h₂ := (geom l hl).2.1 z t
      obtain ⟨hu, hv⟩ := abs_lt.mp h₂
      obtain ⟨ha', hb'⟩ := abs_le.mp h₁
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have h := factorial_fit l (a e) p (fun t => X * Z z t) _ (k e) ha ht (hr.trans hs) hx hf
      ⟨(exp_le_exp.mpr (neg_le_neg hs)).trans (hk e he).1,
        (hk e he).2.trans (exp_le_exp.mpr hs)⟩
    exact ⟨(exp_pos _).le.trans h.1, h.2⟩
  exact glue_factorial edges a b i j S rows A g m (fun l => exp (F (m l) l - K*X))
    n X w L (M + 2*(Fintype.card d : ℝ)) ((2*(2*p+1 : ℝ)+3*K+1)*X)
    hw (by positivity) (by positivity) hsize (hsize.trans (mul_le_mul_of_nonneg_left hL hw))
    (fun l hl z => (hg z l hl).1) (fun _ _ => exp_pos _)
    (fun l hl => (geom l hl).2.2.1) (fun l hl => (geom l hl).2.2.2.1)
    (fun l hl k hk => near l hl k hk (m l) (by rw [sub_self]; exact hpos))
    (fun l hl k hk z hz => (near l hl k hk z hz).trans (neg_nonpos.mpr (exp_pos _).le))
    (fun l hl k hk z _ => hfar l hl k hk z)

end SharpTailsProofs
