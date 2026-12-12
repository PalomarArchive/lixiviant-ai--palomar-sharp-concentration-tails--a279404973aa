module

public import SharpTails.Reset

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset Real

/-- Label sum of each rate times the change of f at x. Rates in the application are nonnegative. -/
def drift {S I : Type} [Fintype I] (rate : S → I → ℝ)
    (dest : S → I → S) (f : S → ℝ) (x : S) : ℝ :=
  ∑ i, rate x i * (f (dest x i) - f x)

/-- Discounted stopped occupation balance. Only the weights u on interior
stocks A enter. The terminal weights v on the finite boundary F record discounted hits.
Omitting terminal mass off F gives the inequality for every nonnegative test.
The rate at each stock may be the occupation average under an adaptive policy. -/
def Occupation {S I : Type} [Fintype I] (rate : S → I → ℝ)
    (dest : S → I → S) (s : S) (A F : Finset S) (u v : S → ℝ) (c : ℝ) : Prop :=
  (∀ x ∈ A, 0 ≤ u x) ∧ (∀ x ∈ F, 0 ≤ v x) ∧
    ∀ f : S → ℝ, (∀ x, 0 ≤ f x) →
      ∑ x ∈ F, v x * f x ≤ f s + ∑ x ∈ A, u x * (drift rate dest f x - c * f x)

/-- Section 3. A local simulation row at a boundary stock converts the reset
value into a lower bound for the simulation value, even at a dead end. -/
theorem boundary_switch {S I : Type} [Fintype I] {rate : S → I → ℝ}
    {dest : S → I → S} {D E : S → ℝ} {x : S} {c L : ℝ}
    (hd : ∀ y, 0 < D y) (hr : ∀ i, 0 ≤ rate x i)
    (row : drift rate dest D x + c * (E x - D x) ≤ 0)
    (cap : (∑ i, rate x i) + c ≤ c * L) (hc : 0 < c) :
    E x ≤ L * D x := by
  have lo : -(∑ i, rate x i) * D x ≤ drift rate dest D x := by
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith [hd (dest x i)]) (hr i)
  apply le_of_mul_le_mul_left _ hc
  linarith [mul_le_mul_of_nonneg_right cap (hd x).le]

/-- Section 3. Discounted crossing bound from local simulation and reset rows.
Each hit has count at least N and at most K. C pays the return switch,
L pays the first switch and exp(c H) removes discounting up to horizon H.
No jump budget or independence of successive labels is required. -/
theorem crossing_from_rows {S I : Type} [Fintype I] {rate : S → I → ℝ}
    {dest : S → I → S} {mass : S → ℕ} {z s : S} {K N : ℕ}
    {D E u v : S → ℝ} {A F : Finset S} {t B b C L c H p : ℝ}
    (occ : Occupation rate dest s A F u v c)
    (raw : p ≤ exp (c*H) * ∑ x ∈ F, v x)
    (reset : ResetRows mass z E K t B b)
    (hd : ∀ x, 0 < D x) (he : ∀ x, 0 < E x)
    (ht : 1 ≤ t) (hB : 0 < B) (hb : 0 < b)
    (hC : 0 < C) (hL : 0 < L) (hc : 0 < c)
    (hs : mass s ≤ K) (out : ∀ x ∈ F, N ≤ mass x ∧ mass x ≤ K)
    (back : D s ≤ C * E s)
    (inside : ∀ x ∈ A, drift rate dest D x + c * (E x - D x) ≤ 0)
    (edge : ∀ x ∈ F, drift rate dest D x + c * (E x - D x) ≤ 0)
    (nonneg : ∀ x ∈ F, ∀ i, 0 ≤ rate x i)
    (cap : ∀ x ∈ F, (∑ i, rate x i) + c ≤ c * L) :
    p * t^N ≤ exp (c*H) * (C * ((b*t)^mass s * exp B) * L) := by
  have ht' : 0 < t := by linarith
  have dv : ∑ x ∈ F, v x * D x ≤ D s := by
    refine (occ.2.2 D (fun x => (hd x).le)).trans (add_le_of_nonpos_right ?_)
    refine Finset.sum_nonpos fun x hx => mul_nonpos_of_nonneg_of_nonpos (occ.1 x hx) ?_
    linarith [inside x hx, mul_pos hc (he x)]
  let W := C * ((b*t)^mass s * exp B) * L
  have hw : 0 ≤ W := by unfold W; positivity
  have point : ∀ x ∈ F, t^N * D s ≤ W * D x := by
    intro x hx
    have sw := boundary_switch hd (nonneg x hx) (edge x hx) (cap x hx) hc
    have r := reset_comparison reset ht' hB hb he s x hs (out x hx).2
    calc
      _ ≤ t ^ mass x * (C * E s) :=
        mul_le_mul (pow_le_pow_right₀ ht (out x hx).1) back (hd s).le (by positivity)
      _ = C * (t ^ mass x * E s) := by ring
      _ ≤ C * ((b*t)^mass s * exp B * E x) := by gcongr
      _ ≤ C * ((b*t)^mass s * exp B * (L * D x)) := by gcongr
      _ = _ := by unfold W; ring
  have tot : (∑ x ∈ F, v x) * (t^N * D s) ≤ W * D s := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left dv hw)
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [mul_left_comm W]
    exact mul_le_mul_of_nonneg_left (point x hx) (occ.2.1 x hx)
  apply le_of_mul_le_mul_right _ (hd s)
  calc
    _ ≤ exp (c*H) * (∑ x ∈ F, v x) * t^N * D s := by have := hd s; gcongr
    _ = exp (c*H) * ((∑ x ∈ F, v x) * (t^N * D s)) := by ring
    _ ≤ exp (c*H) * (W * D s) := by gcongr
    _ = _ := by unfold W; ring


/-- Section 3.2. Explicit onset for the sharp exponent. The switch, discount and
death costs together may grow like (1+H) exp(M V R). The starting population
is at most C₀ V and the inverse birth factor at most R. The two radius tests
are independent of V and H. -/
theorem sharp_exponent {N m : ℕ} {V R H C₀ M p b θ ζ W : ℝ}
    (hV : 1 ≤ V) (hR : 1 ≤ R) (hH : 0 ≤ H)
    (hz : 0 < ζ) (hz' : ζ < 1) (hθ : 1 - ζ / 4 ≤ θ) (hu : θ ≤ 1)
    (hs : (m : ℝ) ≤ C₀ * V) (hk : V*R ≤ N)
    (hb : 0 < b) (hb' : b ≤ R)
    (cost : W ≤ (1+H) * exp (M * V * R))
    (radius : 8 * C₀ ≤ ζ * R) (scale : 2 * M ≤ ζ * log R)
    (cross : p * exp (θ * log R) ^ N ≤ W * (b * exp (θ * log R)) ^ m) :
    p ≤ (1+H) * exp (-(1-ζ) * (V * R * log R)) := by
  have hl := Real.log_nonneg hR
  have hV' : 0 < V := by linarith
  have hR' : 0 < R := by linarith
  have hθ' : 0 ≤ θ := by linarith
  have hstart : (m : ℝ) * (log R + θ * log R) ≤ ζ / 4 * (V * R * log R) := by
    have ha : 8 * (m : ℝ) ≤ ζ * R * V := by
      linarith [mul_le_mul_of_nonneg_right radius hV'.le]
    linarith [mul_le_mul_of_nonneg_right ha hl,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu hl) (Nat.cast_nonneg (α := ℝ) m)]
  have hend : (1 - ζ / 4) * (V * R * log R) ≤ (N : ℝ) * (θ * log R) := by
    linarith [mul_le_mul_of_nonneg_right hk (mul_nonneg hθ' hl),
      mul_le_mul_of_nonneg_right hθ (by positivity : 0 ≤ V * R * log R)]
  apply le_of_mul_le_mul_right _ (show 0 < exp (θ * log R) ^ N by positivity)
  refine cross.trans ?_
  calc
    _ ≤ ((1+H) * exp (M*V*R)) * (R * exp (θ * log R)) ^ m := by gcongr
    _ = (1+H) * exp (M*V*R + m * (log R + θ * log R)) := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_add, Real.exp_log hR', mul_assoc]
    _ ≤ (1+H) * exp (-(1-ζ) * (V*R*log R) + N * (θ * log R)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_right scale (by positivity : 0 ≤ V * R)]
    _ = _ := by rw [Real.exp_add, Real.exp_nat_mul, ← mul_assoc (1+H)]

end SharpTailsProofs
