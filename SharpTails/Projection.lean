module

public import SharpTails.Truncate
public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Transport and projection on a fast component

The transformed test values telescope. One turn of an attaining cycle
controls the remaining endpoint. For a fast projection, strict descents
contract while flat paths use only the number of distinct test values.
-/

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset Real

private theorem transport_error (n : ℕ) (g A u : ℕ → ℝ) (D L : ℝ)
    (hpow : ∀ i < n, A i - u i ≤ L)
    (hop : ∀ i < n, |exp (u i + (A (i+1) - A i)) * g (i+1) -
      exp (u i) * g i| ≤ exp (D/100)) :
    |exp (A n) * g n - exp (A 0) * g 0| ≤ n * exp (L+D/100) := by
  have step : ∀ i < n, |exp (A (i+1)) * g (i+1) - exp (A i) * g i| ≤ exp (L+D/100) := by
    intro i hi
    have h := mul_le_mul (exp_le_exp.mpr (hpow i hi)) (hop i hi) (abs_nonneg _) (exp_pos _).le
    rw [← exp_add, ← abs_of_pos (exp_pos (A i - u i)), ← abs_mul, mul_sub,
      ← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add,
      show A i - u i + (u i + (A (i+1) - A i)) = A (i+1) by ring,
      sub_add_cancel] at h
    exact h
  have bound : ∀ k ≤ n, |exp (A k) * g k - exp (A 0) * g 0| ≤ k * exp (L+D/100) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Nat.cast_succ, add_mul, one_mul, add_comm ((k : ℝ) * _)]
      exact (abs_sub_le _ (exp (A k) * g k) _).trans
        (add_le_add (step k hk) (ih (by omega)))
  exact bound n le_rfl

private theorem half_exp (x : ℝ) (hx : x ≤ -1) : exp x ≤ 1 / 2 := by
  have h : 2 ≤ exp (-x) := by linarith only [hx, add_one_le_exp (-x)]
  rw [exp_neg, inv_eq_one_div] at h
  linarith only [(le_div_iff₀ (exp_pos x)).mp h]

/-- **Section 6, attaining word.** Use logarithmic units. The sequence g gives
the old test along a prefix and one period of total length n, returning at n
to its value at c. S and W are cumulative residual and directional increments,
M and v the corresponding source powers. Assume the record inequality B+W ≤ v,
the short-word bounds, the old absolute edge bound and a period decreasing
total score by at least 2. Then exp(θB)g(0) ≤ exp(D/40), with D = δT.
Only the finite prefix and one period are required. -/
theorem attaining_bound (n c : ℕ) (D θ B : ℝ) (g S W M v : ℕ → ℝ)
    (hd : 400 ≤ D) (hθ : 1/2 ≤ θ) (hθ' : θ ≤ 1)
    (hc : c < n) (hn : (n : ℝ) ≤ exp (D/200))
    (hstart : S 0 + W 0 = 0) (hcycle : g n = g c) (hgc : 0 ≤ g c)
    (hdrop : S n + W n ≤ S c + W c - 2)
    (hrec : ∀ i < n, B + W i ≤ v i)
    (hv : ∀ i < n, 0 ≤ v i) (hS : ∀ i < n, S i ≤ D/1000)
    (hM : ∀ i < n, -D/1000 ≤ M i)
    (hop : ∀ i < n, |exp (M i + v i + θ * ((S (i+1) + W (i+1)) - (S i + W i))) *
       g (i+1) - exp (M i + v i) * g i| ≤ exp (D/100)) :
    exp (θ*B) * g 0 ≤ exp (D/40) := by
  let A := fun i => θ * (B + (S i + W i))
  let u := fun i => M i + v i
  have ht : 0 ≤ θ := by linarith
  have hpow : ∀ i < n, A i - u i ≤ D/500 := by
    intro i hi
    dsimp [A, u]
    linarith only [hM i hi,
      mul_le_mul_of_nonneg_left (hrec i hi) ht, mul_le_mul_of_nonneg_left (hS i hi) ht,
      mul_le_mul_of_nonneg_right hθ' (hv i hi),
      mul_le_mul_of_nonneg_right hθ' (by linarith : 0 ≤ D/1000)]
  have prefixBound : ∀ k ≤ n, |exp (A k) * g k - exp (θ*B) * g 0| ≤ exp (D/50) := by
    intro k hk
    have he := transport_error k g A u D (D/500)
      (fun i hi => hpow i (hi.trans_le hk)) (by
        intro i hi
        rw [show A (i+1) - A i = θ * ((S (i+1) + W (i+1)) - (S i + W i)) by dsimp [A]; ring]
        exact hop i (hi.trans_le hk))
    rw [show A 0 = θ*B by simp [A, hstart]] at he
    apply he.trans
    apply (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hk).trans hn) (exp_pos _).le).trans
    rw [← exp_add, exp_le_exp]
    linarith
  have hhalf : exp (A n) * g n ≤ 1/2 * (exp (A c) * g c) := by
    have h : A n - A c ≤ -1 := by
      dsimp [A]
      linarith only [hθ, mul_le_mul_of_nonneg_left hdrop ht]
    rw [hcycle, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hgc
    have h' := half_exp _ h
    rw [exp_sub] at h'
    exact (div_le_iff₀ (exp_pos _)).mp h'
  have hroom : 3 * exp (D/50) ≤ exp (D/40) := by
    have h : 3 ≤ exp (D/40 - D/50) := by linarith only [hd, add_one_le_exp (D/40-D/50)]
    rw [exp_sub] at h
    exact (le_div_iff₀ (exp_pos _)).mp h
  linarith only [hhalf, hroom, (abs_le.mp (prefixBound n le_rfl)).1,
    (abs_le.mp (prefixBound c hc.le)).2]

private theorem strict_or_flat {S : Type} (D H θ : ℝ) (f P : S → ℝ)
    (Y : S → S) (move : S → S → Prop) (V : Finset ℝ)
    (hD : 100 ≤ D) (hθ : 0 < θ) (hP : ∀ x, 0 ≤ P x)
    (hV : ∀ x, f x ∈ V) (hcard : (V.card : ℝ) ≤ exp (D/30))
    (hstep : ∀ x y, move x y →
      |exp (θ*(P y-P x)) * f y - f x| ≤ exp (-H+D/30))
    (hdown : ∀ x, 0 < P x → ∃ y, move x y ∧ θ * (P x-P y) ≥ 1 ∧ Y y = Y x)
    (hflat : ∀ x, P x = 0 → ∃ (n : ℕ) (p : ℕ → S), p 0 = x ∧ p n = Y x ∧
      (∀ i ≤ n, P (p i) = 0) ∧ (∀ i < n, move (p i) (p (i+1)))) :
    ∀ x, |exp (-θ*P x) * f (Y x) - f x| ≤ exp (-H+D/10) := by
  have flat : ∀ x, P x = 0 → |exp (-θ*P x) * f (Y x) - f x| ≤ exp (-H+D/10) := by
    intro x hx
    obtain ⟨n, p, hp, hp', hz, hm⟩ := hflat x hx
    have hw := flat_walk n (fun i => f (p i)) V (exp (-H+D/30)) (exp_pos _).le
      (fun i _ => hV _) (by
        intro i hi
        have h := hstep _ _ (hm i hi)
        rw [hz (i+1) hi, hz i hi.le, sub_self, mul_zero, exp_zero, one_mul, abs_sub_comm] at h
        exact h)
    rw [hp, hp'] at hw
    rw [hx, mul_zero, exp_zero, one_mul, abs_sub_comm]
    apply hw.trans
    apply (mul_le_mul_of_nonneg_right ((sub_le_self _ (by norm_num : (0 : ℝ) ≤ 1)).trans hcard)
      (exp_pos _).le).trans
    rw [← exp_add, exp_le_exp]
    linarith
  have room : exp (-H+D/30) ≤ 1/2 * exp (-H+D/10) := by
    have h := half_exp ((-H+D/30) - (-H+D/10)) (by linarith)
    rw [exp_sub] at h
    exact (div_le_iff₀ (exp_pos _)).mp h
  have bound : ∀ n : ℕ, ∀ x, θ * P x ≤ n →
      |exp (-θ*P x) * f (Y x) - f x| ≤ exp (-H+D/10) := by
    intro n
    induction n with
    | zero =>
      intro x hx
      apply flat x
      rw [Nat.cast_zero] at hx
      exact le_antisymm (nonpos_of_mul_nonpos_right hx hθ) (hP x)
    | succ n ih =>
      intro x hx
      rcases (hP x).eq_or_lt with hz | hp
      · exact flat x hz.symm
      obtain ⟨y, hxy, hgap, he⟩ := hdown x hp
      rw [Nat.cast_succ] at hx
      have hy := ih y (by linarith only [hx, hgap])
      have hhalf := half_exp (θ * (P y-P x)) (by linarith only [hgap])
      have hdiff : exp (-θ*P x) * f (Y x) - f x =
          exp (θ*(P y-P x)) * (exp (-θ*P y) * f (Y y) - f y)
            + (exp (θ*(P y-P x)) * f y - f x) := by
        rw [he, mul_sub, ← mul_assoc, ← exp_add,
          show θ*(P y-P x) + -θ*P y = -θ*P x by ring]
        ring
      rw [hdiff]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_of_pos (exp_pos _)]
      apply (add_le_add (mul_le_mul hhalf hy (abs_nonneg _) (by norm_num)) (hstep x y hxy)).trans
      linarith only [room]
  intro x
  obtain ⟨n, hn⟩ := exists_nat_ge (θ * P x)
  exact bound n x hn

/-- **Section 6, projection estimate.** H is the cut times the reduced norm and
D is the index gap times that norm, both in logarithmic units. P gives the
potential, Y the chosen minimum in each component. Each allowed short move has
an edge path with the indicated length, prefix overshoot, lower source power
and absolute scaled drift bounds. Positive potentials admit such a move dropping
θP by at least one while preserving Y. Every zero level connects to its chosen
minimum by flat moves. If all test values lie in a set of size at most exp(D/30),
projection has error at most exp(−H+D/10), independently of component size. -/
theorem fast_projection {S : Type} (D H θ : ℝ) (f P : S → ℝ)
    (Y : S → S) (move : S → S → Prop) (V : Finset ℝ)
    (hD : 100 ≤ D) (hθ : 0 < θ) (hθ' : θ ≤ 1) (hP : ∀ x, 0 ≤ P x)
    (hV : ∀ x, f x ∈ V) (hcard : (V.card : ℝ) ≤ exp (D/30))
    (hword : ∀ x y, move x y → ∃ (n : ℕ) (p : ℕ → S) (u : ℕ → ℝ),
      p 0 = x ∧ p n = y ∧ (n : ℝ) ≤ exp (D/100) ∧
      ∀ i < n, P (p i) - P x ≤ D/1000 ∧ H-D/1000 ≤ u i ∧
      |exp (u i + θ*(P (p (i+1)) - P (p i))) * f (p (i+1)) - exp (u i) * f (p i)|
        ≤ exp (D/100))
    (hdown : ∀ x, 0 < P x → ∃ y, move x y ∧ θ * (P x-P y) ≥ 1 ∧ Y y = Y x)
    (hflat : ∀ x, P x = 0 → ∃ (n : ℕ) (p : ℕ → S), p 0 = x ∧ p n = Y x ∧
      (∀ i ≤ n, P (p i) = 0) ∧ (∀ i < n, move (p i) (p (i+1)))) :
    ∀ x, |exp (-θ*P x) * f (Y x) - f x| ≤ exp (-H+D/10) := by
  refine strict_or_flat D H θ f P Y move V hD hθ hP hV hcard ?_ hdown hflat
  intro x y hxy
  obtain ⟨n, p, u, hp, hp', hn, hu⟩ := hword x y hxy
  let A := fun i => θ * (P (p i)-P x)
  have h := transport_error n (fun i => f (p i)) A u D (-H+D/500) (by
    intro i hi
    dsimp [A]
    linarith only [(hu i hi).2.1, mul_le_mul_of_nonneg_left (hu i hi).1 hθ.le,
      mul_le_mul_of_nonneg_right hθ' (by linarith : 0 ≤ D/1000)]) (by
    intro i hi
    rw [show A (i+1) - A i = θ * (P (p (i+1)) - P (p i)) by dsimp [A]; ring]
    exact (hu i hi).2.2)
  dsimp [A] at h
  rw [hp, hp', sub_self, mul_zero, exp_zero, one_mul] at h
  apply h.trans
  apply (mul_le_mul_of_nonneg_right hn (exp_pos _).le).trans
  rw [← exp_add, exp_le_exp]
  linarith

end SharpTailsProofs
