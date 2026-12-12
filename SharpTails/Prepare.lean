module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Signed preparation at bounded prices

Discount the successive cost increments. Work with the correction multiplied
by the common denominator A until the final rescaling of the test.
-/

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset Real

private def q (σ : ℝ) (i : ℕ) := exp (-σ * i)

private def heightFactor (A σ : ℝ) (τ : ℕ → ℝ) (j : ℕ) :=
  A + ∑ i ∈ range j, q σ (i+1) * (τ (i+1) - τ i)

private theorem q_anti {σ : ℝ} (hs : 0 ≤ σ) : Antitone (q σ) :=
  fun _ _ h => exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr h) (by linarith))

private theorem q_le {σ : ℝ} (hs : 0 ≤ σ) (j : ℕ) : q σ j ≤ 1 := by
  simpa [q] using q_anti hs (Nat.zero_le j)

private theorem discounted_cost (A σ : ℝ) (τ : ℕ → ℝ) (j k : ℕ)
    (hs : 0 ≤ σ) (ht : Monotone τ) (hjk : j ≤ k) :
    q σ k * (τ k - τ j) ≤ heightFactor A σ τ k - heightFactor A σ τ j ∧
    heightFactor A σ τ k - heightFactor A σ τ j ≤ q σ (j+1) * (τ k - τ j) := by
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have h : heightFactor A σ τ (k+1) =
        heightFactor A σ τ k + q σ (k+1) * (τ (k+1) - τ k) := by
      dsimp [heightFactor]
      rw [sum_range_succ, add_assoc]
    rw [h]
    constructor
    · have h1 := mul_le_mul_of_nonneg_right (q_anti hs (Nat.le_succ k)) (sub_nonneg.mpr (ht hk))
      linarith only [h1, ih.1]
    · have h2 := mul_le_mul_of_nonneg_right (q_anti hs (Nat.succ_le_succ hk))
        (sub_nonneg.mpr (ht (Nat.le_succ k)))
      linarith only [h2, ih.2]

private theorem height_range (A σ : ℝ) (τ : ℕ → ℝ) (j N : ℕ)
    (hs : 0 ≤ σ) (ht : Monotone τ) (hτ : τ N - τ 0 ≤ A/4) (hj : j ≤ N) :
    A ≤ heightFactor A σ τ j ∧ heightFactor A σ τ j ≤ A + A/4 := by
  have h := discounted_cost A σ τ 0 j hs ht (Nat.zero_le _)
  have h0 : heightFactor A σ τ 0 = A := by simp [heightFactor]
  rw [h0] at h
  have hn := sub_nonneg.mpr (ht (Nat.zero_le j))
  have hq : 0 ≤ q σ j := (exp_pos _).le
  constructor
  · linarith only [h.1, mul_nonneg hq hn]
  · linarith only [h.2, ht hj, hτ, mul_le_of_le_one_left hn (q_le hs 1)]

private def edgeCost (A X w σ : ℝ) (τ : ℕ → ℝ) (j k : ℕ) (o G : ℝ) :=
  exp (X*o-w*G) * heightFactor A σ τ k - exp (X*o) * heightFactor A σ τ j

private theorem level_cost (A X w σ C : ℝ) (τ : ℕ → ℝ) (j k : ℕ) (o : ℝ)
    (hs : 0 ≤ σ) (ht : Monotone τ) (hC : 0 ≤ C)
    (hcost : |τ k - τ j| ≤ C * exp (-X*o)) :
    |edgeCost A X w σ τ j k o 0| ≤ C ∧
    edgeCost A X w σ τ j k o 0 ≤ C * q σ (j+1) := by
  have hbound : exp (X*o) * |τ k - τ j| ≤ C := by
    apply (mul_le_mul_of_nonneg_left hcost (exp_pos _).le).trans
    rw [mul_left_comm, ← exp_add, neg_mul, add_neg_cancel, exp_zero, mul_one]
  unfold edgeCost
  rw [mul_zero, sub_zero, ← mul_sub]
  rcases le_total j k with h | h
  · have hd := discounted_cost A σ τ j k hs ht h
    have hn := sub_nonneg.mpr (ht h)
    have hh := (mul_nonneg (show 0 ≤ q σ k from (exp_pos _).le) hn).trans hd.1
    rw [abs_of_nonneg hn] at hbound
    rw [abs_of_nonneg (mul_nonneg (exp_pos _).le hh)]
    have hle := mul_le_mul_of_nonneg_left hd.2 (exp_pos (X*o)).le
    rw [mul_left_comm] at hle
    have hu := hle.trans (mul_le_mul_of_nonneg_left hbound (show 0 ≤ q σ (j+1) from (exp_pos _).le))
    rw [mul_comm _ C] at hu
    exact ⟨hu.trans (mul_le_of_le_one_right hC (q_le hs _)), hu⟩
  · have hd := discounted_cost A σ τ k j hs ht h
    have hn := sub_nonneg.mpr (ht h)
    have hh := (mul_nonneg (show 0 ≤ q σ j from (exp_pos _).le) hn).trans hd.1
    rw [abs_sub_comm, abs_of_nonneg hn] at hbound
    constructor
    · rw [abs_mul, abs_of_pos (exp_pos _), abs_sub_comm, abs_of_nonneg hh]
      apply le_trans _ hbound
      exact mul_le_mul_of_nonneg_left (hd.2.trans (mul_le_of_le_one_left hn (q_le hs _)))
        (exp_pos _).le
    · exact (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith only [hh])).trans
        (mul_nonneg hC (exp_pos _).le)

private theorem optimal_level (A X w σ : ℝ) (τ : ℕ → ℝ) (j k : ℕ) (o : ℝ)
    (hs : 0 ≤ σ) (ht : Monotone τ) (hcost : τ k + exp (-X*o) ≤ τ j) :
    edgeCost A X w σ τ j k o 0 ≤ -q σ j := by
  have hkj : k ≤ j := by
    by_contra! h
    linarith only [hcost, ht h.le, exp_pos (-X*o)]
  have h := (discounted_cost A σ τ k j hs ht hkj).1
  have hle := (mul_le_mul_of_nonneg_left
    (show exp (-X*o) ≤ τ j - τ k by linarith only [hcost])
    (show 0 ≤ q σ j from (exp_pos _).le)).trans h
  have hmul := mul_le_mul_of_nonneg_left hle (exp_pos (X*o)).le
  rw [mul_left_comm, ← exp_add, neg_mul, add_neg_cancel, exp_zero, mul_one] at hmul
  unfold edgeCost
  rw [mul_zero, sub_zero]
  linarith only [hmul]

private theorem negative_cost (A X w σ C γ : ℝ) (τ : ℕ → ℝ) (j k N : ℕ) (o G : ℝ)
    (hA : 4 ≤ A) (hC : 2*A ≤ C) (hγ : 0 ≤ γ) (hw : 0 ≤ w) (hw' : w ≤ X) (hs : 0 ≤ σ)
    (hsN : σ * ((N : ℝ)+1) ≤ (X-w)*γ) (ht : Monotone τ) (hτ : τ N - τ 0 ≤ A/4)
    (hj : j ≤ N) (hk : k ≤ N) (ho : o ≤ -γ) (hG : o ≤ G) :
    |edgeCost A X w σ τ j k o G| ≤ C ∧
    edgeCost A X w σ τ j k o G ≤ C * q σ (j+1) := by
  have hj' := height_range A σ τ j N hs ht hτ hj
  have hk' := height_range A σ τ k N hs ht hτ hk
  have h1 : -(X-w)*γ ≤ -σ * (↑(j+1 : ℕ) : ℝ) := by
    rw [Nat.cast_succ]
    linarith only [hsN, mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj : (j : ℝ) ≤ N) hs]
  have h2 : X*o - w*G ≤ -(X-w)*γ := by
    linarith only [mul_le_mul_of_nonneg_left ho (sub_nonneg.mpr hw'),
      mul_le_mul_of_nonneg_left hG hw]
  have h3 : 0 ≤ exp (X*o-w*G) * heightFactor A σ τ k :=
    mul_nonneg (exp_pos _).le (by linarith only [hA, hk'.1])
  have h4 : 0 ≤ exp (X*o) * heightFactor A σ τ j :=
    mul_nonneg (exp_pos _).le (by linarith only [hA, hj'.1])
  have h5 : exp (X*o-w*G) * heightFactor A σ τ k ≤ C * q σ (j+1) := by
    rw [mul_comm C]
    exact mul_le_mul (exp_le_exp.mpr (h2.trans h1)) (by linarith only [hC, hk'.2, hA])
      (by linarith only [hk'.1, hA]) (exp_pos _).le
  have h6 : exp (X*o) * heightFactor A σ τ j ≤ C := by
    apply le_trans (mul_le_of_le_one_left (by linarith only [hA, hj'.1] : 0 ≤ heightFactor A σ τ j)
      (exp_le_one_iff.mpr ?_))
    · linarith only [hj'.2, hC, hA]
    · exact mul_nonpos_of_nonneg_of_nonpos (hw.trans hw') (by linarith only [ho, hγ])
  have h7 : C * q σ (j+1) ≤ C :=
    mul_le_of_le_one_right (by linarith only [hC, hA]) (q_le hs _)
  unfold edgeCost
  exact ⟨abs_le.mpr ⟨by linarith only [h3, h6], by linarith only [h4, h5, h7]⟩,
    by linarith only [h4, h5]⟩

private theorem drop_cost (A X w σ C γ : ℝ) (τ : ℕ → ℝ) (j k N : ℕ) (G : ℝ)
    (hA : 4 ≤ A) (hC : 2*A ≤ C) (hw : 0 ≤ w) (hγ : 3 ≤ w*γ) (hs : 0 ≤ σ)
    (ht : Monotone τ) (hτ : τ N - τ 0 ≤ A/4) (hj : j ≤ N) (hk : k ≤ N)
    (hG : γ ≤ G) :
    |edgeCost A X w σ τ j k 0 G| ≤ C ∧
    edgeCost A X w σ τ j k 0 G ≤ -q σ j := by
  have hj' := height_range A σ τ j N hs ht hτ hj
  have hk' := height_range A σ τ k N hs ht hτ hk
  have h1 : 4 ≤ exp (w*G) := by
    linarith only [add_one_le_exp (w*G), hγ, mul_le_mul_of_nonneg_left hG hw]
  have h2 : exp (-(w*G)) ≤ 1/4 := by
    rw [exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (by norm_num : (0:ℝ)<4)]
    linarith only [h1]
  have h3 := mul_le_mul_of_nonneg_right h2
    (by linarith only [hA, hk'.1] : 0 ≤ heightFactor A σ τ k)
  have h4 := mul_nonneg (exp_pos (-(w*G))).le
    (by linarith only [hA, hk'.1] : 0 ≤ heightFactor A σ τ k)
  unfold edgeCost
  rw [mul_zero, zero_sub, exp_zero, one_mul]
  have h5 : exp (-(w*G)) * heightFactor A σ τ k - heightFactor A σ τ j ≤ -q σ j := by
    linarith only [hA, hj'.1, hk'.2, h3, q_le hs j]
  exact ⟨abs_le.mpr ⟨by linarith only [h4, hj'.2, hA, hC],
    by linarith only [h5, hC, hA, show 0 < q σ j from exp_pos _]⟩, h5⟩

private theorem row_budget {E : Type} (I : Finset E) (f c : E → ℝ) (j : ℕ)
    (C σ : ℝ) (hC : 0 ≤ C)
    (hsize : 2 * ((I.card : ℝ)+1) * C ≤ exp (σ/2))
    (hc : ∀ e ∈ I, exp (-σ/4) ≤ c e ∧ c e ≤ exp (σ/4))
    (hu : ∀ e ∈ I, f e ≤ C * q σ (j+1))
    (hw : ∃ e ∈ I, f e ≤ -q σ j) :
    ∑ e ∈ I, c e * f e ≤ -(exp (-σ/4) * q σ j) / 2 := by
  classical
  obtain ⟨e, he, hsave⟩ := hw
  let D := C * q σ (j+1) * exp (σ/4)
  have hq : 0 < q σ (j+1) := exp_pos _
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hs : ∑ i ∈ I.erase e, c i * f i ≤ I.card * D := by
    calc
      _ ≤ ∑ _ ∈ I.erase e, D := by
        refine sum_le_sum fun i hi => ?_
        have h := (mem_erase.mp hi).2
        rw [mul_comm]
        exact mul_le_mul (hu i h) (hc i h).2 ((exp_pos _).le.trans (hc i h).1) (by positivity)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset _ _))) hD
  have hgood : c e * f e ≤ -(exp (-σ/4) * q σ j) := by
    apply (mul_le_mul_of_nonneg_left hsave ((exp_pos _).le.trans (hc e he).1)).trans
    rw [mul_neg, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (hc e he).1 (exp_pos _).le
  have hbudget : 2 * (I.card * D) ≤ exp (-σ/4) * q σ j := by
    have hn : 2 * I.card * C ≤ exp (σ/2) := by linarith only [hsize, hC]
    dsimp [D, q]
    rw [Nat.cast_succ, show -σ * ((j : ℝ) + 1) =
      -σ * (j : ℝ) - σ by ring]
    calc
      _ = 2 * I.card * C * (exp (-σ*j - σ) * exp (σ/4)) := by ring
      _ ≤ exp (σ/2) * (exp (-σ*j - σ) * exp (σ/4)) :=
        mul_le_mul_of_nonneg_right hn (by positivity)
      _ = _ := by simp only [← exp_add]; congr 1; ring
  rw [← add_sum_erase I _ he]
  linarith only [hs, hgood, hbudget]

private theorem rescale_row {E : Type} (I : Finset E) (F c : E → ℝ)
    (A C X B σ : ℝ) (j N : ℕ)
    (hA : 4 ≤ A) (hC : 2*A ≤ C) (hX : 0 ≤ X) (hB : |B| ≤ X)
    (hs : 0 ≤ σ) (hj : j ≤ N) (hN : σ*((N : ℝ)+1) ≤ X)
    (hsize : 2 * ((I.card : ℝ)+1) * C ≤ exp (σ/2))
    (hc : ∀ e ∈ I, exp (-σ/4) ≤ c e ∧ c e ≤ exp (σ/4))
    (hu : ∀ e ∈ I, |F e| ≤ C ∧ F e ≤ C * q σ (j+1))
    (hw : ∃ e ∈ I, F e ≤ -q σ j) :
    (∀ e ∈ I, |exp B / A * F e| ≤ exp (3*X)) ∧
    (∑ e ∈ I, c e * (exp B / A * F e)) ≤ -exp (-3*X) := by
  have hA' : 0 < A := by linarith
  have hC' : 0 ≤ C := by linarith
  have hCc : C ≤ exp (σ/2) := by
    linarith only [hsize, hC', mul_nonneg (Nat.cast_nonneg I.card) hC']
  have hsX : σ ≤ X := by linarith only [hN, mul_nonneg hs (Nat.cast_nonneg N)]
  have hNN := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj : (j : ℝ) ≤ N) hs
  constructor
  · intro e he
    rw [abs_mul, abs_of_pos (by positivity : 0 < exp B / A)]
    have hle : exp B / A ≤ exp B := div_le_self (exp_pos _).le (by linarith)
    apply (mul_le_mul hle ((hu e he).1.trans hCc) (abs_nonneg _) (exp_pos _).le).trans
    rw [← exp_add, exp_le_exp]
    linarith only [hsX, hX, (abs_le.mp hB).2]
  have h := row_budget I F c j C σ hC' hsize hc (fun e he => (hu e he).2) hw
  simp_rw [mul_left_comm _ (exp B / A), ← mul_sum]
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ exp B / A)).trans
  rw [neg_div, mul_neg, neg_le_neg_iff, div_mul_div_comm,
    le_div_iff₀ (by positivity : 0 < A*2)]
  apply (mul_le_mul_of_nonneg_left (by linarith only [hC, hCc] : A*2 ≤ exp (σ/2))
    (exp_pos _).le).trans
  unfold q
  rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]
  linarith only [hN, hNN, hs, hX, (abs_le.mp hB).1]

private theorem price_scale (X w A σ u v Q R o G : ℝ) (τ : ℕ → ℝ) (j k : ℕ)
    (ho : o = u - Q) (hG : G = R - Q - (v-u)) :
    exp ((X-w)*u+w*v) * (exp (-w*R) * (heightFactor A σ τ k / A)) -
      exp (X*u) * (exp (-w*Q) * (heightFactor A σ τ j / A)) =
    exp ((X-w)*Q) / A * edgeCost A X w σ τ j k o G := by
  unfold edgeCost
  rw [← mul_assoc, ← mul_assoc (exp (X*u)), ← exp_add, ← exp_add,
    show (X-w)*u+w*v + -w*R = (X-w)*Q + (X*o-w*G) by rw [ho, hG]; ring,
    show X*u + -w*Q = (X-w)*Q + X*o by rw [ho]; ring, exp_add, exp_add ((X-w)*Q)]
  ring

private theorem classify (A X w σ C γ : ℝ) (τ : ℕ → ℝ) (j k N : ℕ) (o G : ℝ)
    (hA : 4 ≤ A) (hC : 2*A ≤ C) (hγ : 0 ≤ γ) (hw : 0 ≤ w) (hw' : w ≤ X)
    (hsep : 3 ≤ w*γ) (hs : 0 ≤ σ) (hsN : σ * ((N : ℝ)+1) ≤ (X-w)*γ)
    (ht : Monotone τ) (hτ : τ N - τ 0 ≤ A/4) (hj : j ≤ N) (hk : k ≤ N)
    (h : (o ≤ -γ ∧ o ≤ G) ∨ (o = 0 ∧ γ ≤ G) ∨
      (0 ≤ o ∧ G = 0 ∧ |τ k - τ j| ≤ C * exp (-X*o))) :
    |edgeCost A X w σ τ j k o G| ≤ C ∧
    edgeCost A X w σ τ j k o G ≤ C * q σ (j+1) := by
  rcases h with ⟨h1,h2⟩ | ⟨rfl,h2⟩ | ⟨_,rfl,h3⟩
  · exact negative_cost A X w σ C γ τ j k N o G hA hC hγ hw hw' hs hsN ht hτ hj hk h1 h2
  · have hh := drop_cost A X w σ C γ τ j k N G hA hC hw hsep hs ht hτ hj hk h2
    exact ⟨hh.1, hh.2.trans ((neg_nonpos.mpr (exp_pos _).le).trans
      (mul_nonneg (by linarith) (exp_pos _).le))⟩
  · exact level_cost A X w σ C τ j k o hs ht (by linarith) h3

/-- **Section 6, bounded-price test by discounted preparation.** At log pressure
X and log tilt w, supply heights Q, source and destination powers u,v, and costs
τ indexed by ranks j ≤ N. The order is o=u−Q(l), the drop G=Q(r)−Q(l)−(v−u).
Negative orders and positive drops at order zero have gap γ. Level moves obey
the displayed two-sided cost bound and each row has a drop or a cost-saving
first move. Under the stated size and gap inequalities the explicit rank
discount produces a positive test. Every edge has absolute drift at most
exp(3X), and each row has drift at most −exp(−3X) simultaneously for all
multipliers in exp(±σ/4). Here σ is the log discount and A is a common
denominator, for example four times one plus the maximal preparation length.
Existence of the height and cost data is separate. -/
theorem prepare_discounted {S E : Type} (I : S → Finset E) (l r : E → S)
    (u v o G : E → ℝ) (Q : S → ℝ) (j : S → ℕ) (τ : ℕ → ℝ) (N : ℕ)
    (X w σ γ A C : ℝ) (hw : 0 ≤ w) (hw' : w ≤ X) (hs : 0 < σ)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hsep : 3 ≤ w*γ)
    (hN : σ * ((N : ℝ)+1) ≤ (X-w)*γ) (hA : 4 ≤ A) (hC : 2*A ≤ C)
    (hsize : ∀ x, 2 * (((I x).card : ℝ)+1) * C ≤ exp (σ/2))
    (hQ : ∀ x, |(X-w)*Q x| ≤ X) (hj : ∀ x, j x ≤ N)
    (ht : Monotone τ) (hτ : τ N - τ 0 ≤ A/4)
    (hl : ∀ x e, e ∈ I x → l e = x)
    (ho : ∀ e, o e = u e - Q (l e))
    (hG : ∀ e, G e = Q (r e) - Q (l e) - (v e-u e))
    (hclass : ∀ e, (o e ≤ -γ ∧ o e ≤ G e) ∨ (o e = 0 ∧ γ ≤ G e) ∨
      (0 ≤ o e ∧ G e = 0 ∧ |τ (j (r e)) - τ (j (l e))| ≤ C * exp (-X*o e)))
    (hwit : ∀ x, ∃ e ∈ I x, (o e = 0 ∧ γ ≤ G e) ∨
      (0 ≤ o e ∧ G e = 0 ∧ τ (j (r e)) + exp (-X*o e) ≤ τ (j x))) :
    let g := fun x => exp (-w * Q x) *
      ((A + ∑ i ∈ range (j x), exp (-σ * (↑(i+1 : ℕ) : ℝ)) * (τ (i+1) - τ i)) / A)
    let D := fun e => exp ((X-w)*u e+w*v e) * g (r e) - exp (X*u e) * g (l e)
    (∀ x, 0 < g x) ∧ (∀ e, |D e| ≤ exp (3*X)) ∧
    ∀ (x : S) (c : E → ℝ), (∀ e ∈ I x, exp (-σ/4) ≤ c e ∧ c e ≤ exp (σ/4)) →
      (∑ e ∈ I x, c e * D e) ≤ -exp (-3*X) := by
  intro g D
  have hX := hw.trans hw'
  have hA' : 0 < A := by linarith only [hA]
  have hN' : σ*((N : ℝ)+1) ≤ X := hN.trans
    ((mul_le_of_le_one_right (sub_nonneg.mpr hw') hγ').trans (sub_le_self _ hw))
  let F := fun e => edgeCost A X w σ τ (j (l e)) (j (r e)) (o e) (G e)
  have hF : ∀ e, |F e| ≤ C ∧ F e ≤ C * q σ (j (l e)+1) := fun e =>
    classify A X w σ C γ τ _ _ N _ _ hA hC hγ.le hw hw' hsep hs.le hN ht hτ
      (hj _) (hj _) (hclass e)
  have hD : ∀ e, D e = exp ((X-w)*Q (l e)) / A * F e := fun e =>
    price_scale X w A σ (u e) (v e) (Q (l e)) (Q (r e)) (o e) (G e) τ
      (j (l e)) (j (r e)) (ho e) (hG e)
  refine ⟨?_, ?_, ?_⟩
  · intro x
    exact mul_pos (exp_pos _) (div_pos
      (hA'.trans_le (height_range A σ τ (j x) N hs.le ht hτ (hj x)).1) hA')
  · intro e
    have hC' : 0 ≤ C := by linarith only [hA, hC]
    have hc : C ≤ exp (σ/2) := by
      linarith only [hsize (l e), hC', mul_nonneg (Nat.cast_nonneg (I (l e)).card) hC']
    have hsX : σ ≤ X := by linarith only [hN', mul_nonneg hs.le (Nat.cast_nonneg N)]
    rw [hD, abs_mul, abs_of_pos (show 0 < exp ((X-w)*Q (l e)) / A by positivity)]
    apply (mul_le_mul (div_le_self (exp_pos _).le (by linarith only [hA] : 1 ≤ A))
      ((hF e).1.trans hc) (abs_nonneg _) (exp_pos _).le).trans
    rw [← exp_add, exp_le_exp]
    linarith only [hsX, hX, (abs_le.mp (hQ (l e))).2]
  intro x c hc
  have hu : ∀ e ∈ I x, |F e| ≤ C ∧ F e ≤ C * q σ (j x+1) := by
    intro e he
    exact ⟨(hF e).1, by simpa only [hl x e he] using (hF e).2⟩
  have hgood : ∃ e ∈ I x, F e ≤ -q σ (j x) := by
    obtain ⟨e, he, hh⟩ := hwit x
    refine ⟨e, he, ?_⟩
    dsimp [F]
    rw [hl x e he]
    rcases hh with ⟨h,hg⟩ | ⟨_,hg,h⟩
    · rw [h]
      exact (drop_cost A X w σ C γ τ _ _ N _ hA hC hw hsep hs.le ht hτ
        (hj x) (hj (r e)) hg).2
    · rw [hg]
      exact optimal_level A X w σ τ _ _ _ hs.le ht h
  have hrow := rescale_row (I x) F c A C X ((X-w)*Q x) σ (j x) N
    hA hC hX (hQ x) hs.le (hj x) hN' (hsize x) hc hu hgood
  apply le_trans _ hrow.2
  exact le_of_eq (sum_congr rfl fun e he => by rw [hD, hl x e he])

end SharpTailsProofs
