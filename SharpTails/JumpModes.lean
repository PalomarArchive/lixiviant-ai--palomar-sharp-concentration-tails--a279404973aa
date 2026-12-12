module

public import SharpTails.JumpTerms

/-! Evaluation of the two lifted rows in the units of the original network. -/

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset Real

private theorem jump_split {d : ℕ} {I : Type} [Fintype I] (q N Z w : ℕ)
    (x : Fin d → ℕ) (y z : I → Fin d → ℕ) (k : I → ℝ) (m : Bool)
    (f : (Fin d ⊕ Fin 8 → ℕ) → ℝ) (V X u : ℝ) :
    let l := jumpStock q N Z w m x
    factorialRow (fun _ => univ) (jumpLiftA q y) (jumpLiftB q z) jumpLiftIn jumpLiftOut X u
      (jumpCoeffs q N Z (countStock x) V y k) l f =
    (∑ e, jumpTerm X u f l (jumpPad q true (y e)) (jumpPad q true (z e)) 0 0
      (k e / jumpCorr q N Z (countStock x) (countStock (y e)) V)) +
    ((∑ j : Fin d, jumpTerm X u f l (jumpPad q false (Pi.single j 1)) (jumpPad q false 0)
      0 1 (1 / jumpCorr q N Z (countStock x) 1 V)) +
    ((∑ j : Fin d, jumpTerm X u f l (jumpPad q false 0) (jumpPad q false (Pi.single j 1))
      1 0 (1 / jumpCorr q N Z (countStock x) 0 V)) +
    (jumpTerm X u f l (jumpSwitch q true) (jumpSwitch q false) 0 0 1 +
     jumpTerm X u f l (jumpSwitch q false) (jumpSwitch q true) 0 0 1))) := by
  simp only [factorialRow, Fintype.sum_sum_type, Fintype.sum_bool]
  rfl

theorem jump_simulated {d q N Z w : ℕ} {I : Type} [Fintype I] {V : ℝ}
    (x : Fin d → ℕ) (y z : I → Fin d → ℕ) (k : I → ℝ) (X u : ℝ)
    (f : (Fin d ⊕ Fin 8 → ℕ) → ℝ) (hx : 2*(countStock x+q) ≤ N)
    (hy : ∀ i, countStock (y i) ≤ q) (hz : ∀ i, countStock (z i) ≤ q)
    (hw : 1 ≤ w) (hV : 0 < V) (hN : 0 < (N : ℝ))
    (hc : ∀ i ≤ q, 0 < jumpCorr q N Z (countStock x) i V)
    (h : factorialRow (fun _ => univ) (jumpLiftA q y) (jumpLiftB q z) jumpLiftIn jumpLiftOut X u
      (jumpCoeffs q N Z (countStock x) V y k) (jumpStock q N Z w true x) f ≤ 0) :
    let D := fun x => f (jumpStock q N Z w true x)
    let E := fun x => f (jumpStock q N Z w false x)
    drift (jumpRate V y k) (jumpDest y z) D x +
      ((Nat.factorial (2*q+1) : ℝ) * V / (w * (N : ℝ)^(2*q))) * (E x - D x) ≤ 0 := by
  intro D E
  rw [jump_split] at h
  have hsim (i : I) := jumpTerm_same (Z := Z) x (y i) (z i) X u (k i) f 0 0 true hx
    (hy i) (hz i) hw hV hN (hc _ (hy i))
  have hx' (a b : Fin d → ℕ) (i j : ℕ) (s : ℝ) := jumpTerm_cross q N Z w x a b X u s f i j true
  have hf := jumpTerm_switch q N Z w x X u f true true
  have hr := jumpTerm_switch q N Z w x X u f true false
  simp at hx' hf hr
  simp only [hsim, hx', hf, hr, Nat.cast_zero,
    mul_zero, exp_zero, sub_self, mul_one, one_mul, sum_const_zero, add_zero, zero_add] at h
  rw [show (∑ i, w * (N : ℝ) ^ (2*q) / V * (k i * jumpScale V x (y i)) *
        (f (jumpStock q N Z w true (x-y i+z i)) - f (jumpStock q N Z w true x))) =
      w * (N : ℝ) ^ (2*q) / V * drift (jumpRate V y k) (jumpDest y z) D x by
    simp only [drift, Finset.mul_sum, jumpRate, jumpDest, D, mul_assoc]] at h
  have hw' : 0 < (w : ℝ) := by exact_mod_cast (show 0 < w from hw)
  let P := (w : ℝ) * N ^ (2*q)
  have hp : 0 < P := by unfold P; positivity
  apply le_of_mul_le_mul_left _ (div_pos hp hV)
  rw [mul_zero, mul_add, ← mul_assoc (P / V) _ (E x - D x)]
  rw [show P / V * ((Nat.factorial (2*q+1) : ℝ) * V / (w * (N : ℝ)^(2*q))) =
    (Nat.factorial (2*q+1) : ℝ) by unfold P; field_simp]
  exact h

theorem jump_reset {d q N Z w : ℕ} {I : Type} [Fintype I] {V R : ℝ}
    (x : Fin d → ℕ) (y z : I → Fin d → ℕ) (k : I → ℝ) (u : ℝ)
    (f : (Fin d ⊕ Fin 8 → ℕ) → ℝ) (hx : 2*(countStock x+q) ≤ N)
    (hq : 1 ≤ q) (hw : 1 ≤ w) (hV : 0 < V) (hN : 0 < (N : ℝ)) (hr : 0 < R)
    (hc : ∀ i ≤ q, 0 < jumpCorr q N Z (countStock x) i V)
    (h : factorialRow (fun _ => univ) (jumpLiftA q y) (jumpLiftB q z) jumpLiftIn jumpLiftOut
      (log R) u (jumpCoeffs q N Z (countStock x) V y k) (jumpStock q N Z w false x) f ≤ 0) :
    let D := fun x => f (jumpStock q N Z w true x)
    let E := fun x => f (jumpStock q N Z w false x)
    let r := (Nat.factorial (2*q) : ℝ) * (w+1) * V / (w * (N : ℝ)^(2*q))
    r * D x + exp u * (∑ i, (x i : ℝ) * E (Function.update x i (x i - 1))) +
      (R*V / exp u) * (∑ i, E (Function.update x i (x i + 1))) ≤
      (r + countStock x + d*(R*V)) * E x := by
  intro D E r
  rw [jump_split] at h
  have hd (i : Fin d) := jumpTerm_death x i (log R) u f hx hq hw hV hN (hc 1 hq)
  have hb (i : Fin d) := jumpTerm_birth x i u f hx hq hw hV hN hr (hc 0 (Nat.zero_le _))
  have hsim (i : I) := jumpTerm_cross q N Z w x (y i) (z i) (log R) u
    (k i / jumpCorr q N Z (countStock x) (countStock (y i)) V) f 0 0 false
  have hf := jumpTerm_switch q N Z w x (log R) u f false true
  have hback := jumpTerm_switch q N Z w x (log R) u f false false
  simp at hsim hf hback
  simp only [hsim, hd, hb, hf, hback,
    sum_const_zero, zero_add] at h
  let P := (w : ℝ) * N ^ (2*q)
  have hw' : 0 < (w : ℝ) := by exact_mod_cast (show 0 < w from hw)
  have hp : 0 < P := by unfold P; positivity
  have h₁ :
      (∑ i, P / V * ((x i : ℝ) * (exp u * E (Function.update x i (x i - 1)) - E x))) =
      P / V * (exp u * (∑ i, (x i : ℝ) * E (Function.update x i (x i - 1))) -
        (countStock x : ℝ) * E x) := by
    unfold countStock
    rw [Nat.cast_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  have h₂ :
      (∑ i, P / V * ((R*V / exp u) * E (Function.update x i (x i + 1)) - R*V*E x)) =
      P / V * ((R*V / exp u) * (∑ i, E (Function.update x i (x i + 1))) -
        (d:ℝ)*(R*V)*E x) := by
    rw [← Finset.mul_sum, sum_sub_distrib, ← Finset.mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_assoc (d:ℝ)]
  have h₃ : P / V * r = (Nat.factorial (2*q) : ℝ) * (w + 1) := by
    unfold P r
    field_simp
  change (∑ i, P / V * ((x i : ℝ) * (exp u * E (Function.update x i (x i - 1)) - E x))) +
    ((∑ i, P / V * ((R*V / exp u) * E (Function.update x i (x i + 1)) - R*V*E x)) +
      (Nat.factorial (2*q) : ℝ) * (w + 1) * (D x - E x)) ≤ 0 at h
  rw [h₁, h₂, ← h₃] at h
  apply le_of_mul_le_mul_left _ (div_pos hp hV)
  linarith only [h]

end SharpTailsProofs

end
