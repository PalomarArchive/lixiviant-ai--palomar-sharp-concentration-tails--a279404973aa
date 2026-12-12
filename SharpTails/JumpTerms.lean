module

public import SharpTails.JumpProducts

/-! Contributions of simulation, reset and switch labels in the finite test. -/

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset Real

def jumpTerm {d : ℕ} (X u : ℝ) (f : (Fin d ⊕ Fin 8 → ℕ) → ℝ)
    (l a b : Fin d ⊕ Fin 8 → ℕ) (i j : ℕ) (k : ℝ) : ℝ :=
  k * jumpFall l a * exp (X*i) * (exp (u * ((j:ℝ)-i)) * f (l-a+b) - f l)

def jumpCoeffs {I : Type} {d : ℕ} (q N Z m : ℕ) (V : ℝ) (y : I → Fin d → ℕ)
    (k : I → ℝ) : I ⊕ Fin d ⊕ Fin d ⊕ Bool → ℝ :=
  Sum.elim (fun e => k e / jumpCorr q N Z m (countStock (y e)) V)
    (Sum.elim (fun _ => 1 / jumpCorr q N Z m 1 V)
      (Sum.elim (fun _ => 1 / jumpCorr q N Z m 0 V) (fun _ => 1)))

theorem jumpTerm_cross {d : ℕ} (q N Z w : ℕ) (x y z : Fin d → ℕ) (X u k : ℝ)
    (f : (Fin d ⊕ Fin 8 → ℕ) → ℝ) (i j : ℕ) (m : Bool) :
    jumpTerm X u f (jumpStock q N Z w m x) (jumpPad q (!m) y) (jumpPad q (!m) z)
      i j k = 0 := by
  cases m <;> simp [jumpTerm, jump_pad_weight]

theorem jumpTerm_switch {d : ℕ} (q N Z w : ℕ) (x : Fin d → ℕ) (X u : ℝ)
    (f : (Fin d ⊕ Fin 8 → ℕ) → ℝ) (m v : Bool) :
    jumpTerm X u f (jumpStock q N Z w m x) (jumpSwitch q v) (jumpSwitch q (!v)) 0 0 1 =
      if m = v then (if v then (Nat.factorial (2*q+1) : ℝ)
        else (Nat.factorial (2*q) : ℝ) * (w + 1)) *
        (f (jumpStock q N Z w (!v) x) - f (jumpStock q N Z w v x)) else 0 := by
  by_cases h : m = v
  · subst m
    simp [jumpTerm, jump_switch_weight, jump_stock_switch]
  · simp [jumpTerm, jump_switch_weight, h]

theorem jumpTerm_same {d q N Z w : ℕ} {V : ℝ} (x y z : Fin d → ℕ) (X u k : ℝ)
    (f : (Fin d ⊕ Fin 8 → ℕ) → ℝ) (i j : ℕ) (m : Bool)
    (hx : 2*(countStock x+q) ≤ N) (hy : countStock y ≤ q) (hz : countStock z ≤ q)
    (hw : 1 ≤ w) (hV : 0 < V) (hN : 0 < (N : ℝ))
    (hc : 0 < jumpCorr q N Z (countStock x) (countStock y) V) :
    jumpTerm X u f (jumpStock q N Z w m x) (jumpPad q m y) (jumpPad q m z) i j
      (k / jumpCorr q N Z (countStock x) (countStock y) V) =
      ((w : ℝ) * N^(2*q) / V) * (k * jumpScale V x y) * exp (X*i) *
        (exp (u * ((j:ℝ)-i)) * f (jumpStock q N Z w m (x-y+z)) -
          f (jumpStock q N Z w m x)) := by
  unfold jumpTerm
  simp only [jump_pad_weight, ↓reduceIte]
  rw [jump_factor x y k hV hN hc]
  by_cases h : y ≤ x
  · rw [jump_stock_update m hx h hy hz hw]
  · simp [jumpScale_disabled V x y h]

theorem jumpTerm_death {d q N Z w : ℕ} {V : ℝ} (x : Fin d → ℕ) (j : Fin d) (X u : ℝ)
    (f : (Fin d ⊕ Fin 8 → ℕ) → ℝ) (hx : 2*(countStock x+q) ≤ N) (hq : 1 ≤ q)
    (hw : 1 ≤ w) (hV : 0 < V) (hN : 0 < (N : ℝ))
    (hc : 0 < jumpCorr q N Z (countStock x) 1 V) :
    jumpTerm X u f (jumpStock q N Z w false x)
      (jumpPad q false (Pi.single j 1)) (jumpPad q false 0) 0 1
      (1 / jumpCorr q N Z (countStock x) 1 V) =
      ((w : ℝ) * N^(2*q) / V) * ((x j : ℝ) *
        (exp u * f (jumpStock q N Z w false (Function.update x j (x j - 1))) -
          f (jumpStock q N Z w false x))) := by
  have h := jumpTerm_same x (Pi.single j 1) 0 X u 1 f 0 1 false hx
    (by rw [jump_count_unit]; exact hq) (by rw [jump_count_zero]; omega) hw hV hN
    (by rw [jump_count_unit]; exact hc)
  have hscale : jumpScale V x (Pi.single j 1) = x j := by
    change V * jumpFall x (Pi.single j 1) / V ^ countStock (Pi.single j 1 : Fin d → ℕ) = _
    rw [jump_count_unit, jump_fall_unit, pow_one, mul_div_cancel_left₀ _ hV.ne']
  rw [jump_count_unit, hscale, jump_unit_dec] at h
  rw [h]
  simp [mul_assoc]

theorem jumpTerm_birth {d q N Z w : ℕ} {V R : ℝ} (x : Fin d → ℕ) (j : Fin d) (u : ℝ)
    (f : (Fin d ⊕ Fin 8 → ℕ) → ℝ) (hx : 2*(countStock x+q) ≤ N) (hq : 1 ≤ q)
    (hw : 1 ≤ w) (hV : 0 < V) (hN : 0 < (N : ℝ)) (hr : 0 < R)
    (hc : 0 < jumpCorr q N Z (countStock x) 0 V) :
    jumpTerm (log R) u f (jumpStock q N Z w false x)
      (jumpPad q false 0) (jumpPad q false (Pi.single j 1)) 1 0
      (1 / jumpCorr q N Z (countStock x) 0 V) =
      ((w : ℝ) * N^(2*q) / V) *
        ((R*V / exp u) * f (jumpStock q N Z w false (Function.update x j (x j + 1))) -
          R*V * f (jumpStock q N Z w false x)) := by
  have h := jumpTerm_same x 0 (Pi.single j 1) (log R) u 1 f 1 0 false hx
    (by rw [jump_count_zero]; omega) (by rw [jump_count_unit]; exact hq) hw hV hN
    (by rw [jump_count_zero]; exact hc)
  have hscale : jumpScale V x 0 = V := by
    change V * jumpFall x 0 / V ^ countStock (0 : Fin d → ℕ) = _
    rw [jump_count_zero, jump_fall_zero]
    simp
  rw [jump_count_zero, hscale, show x - 0 = x by ext; simp, jump_unit_inc] at h
  rw [h]
  simp only [Nat.cast_one, Nat.cast_zero, mul_one, one_mul, zero_sub, mul_neg,
    exp_neg, exp_log hr, div_eq_mul_inv]
  ring

end SharpTailsProofs

end
