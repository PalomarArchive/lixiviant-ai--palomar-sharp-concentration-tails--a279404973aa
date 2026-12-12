module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Uniform onset for the two switch rates

Retain the exact rounded particle budgets. Each appearance of the duration
is accounted for before absorbing the polynomial losses.
-/

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Real

private theorem switches {A D V H w P : ℝ} (ha : 1 ≤ A) (hd : 1 ≤ D)
    (hv : 1 ≤ V) (hh : 0 ≤ H) (hw : 1 + H ≤ w) (hp : V ≤ P) :
    let c := A * V / (w * P)
    let r := D * (w + 1) * V / (w * P)
    c * H ≤ A ∧ r ≤ 2 * D ∧ 1 ≤ r * P ∧ 1 ≤ c * (w * P) := by
  have hA : 0 < A := by linarith
  have hD : 0 < D := by linarith
  have hP : 0 < P := by linarith
  have hW : 0 < w := by linarith
  have hV : 0 < V := by linarith
  have hWP := mul_pos hW hP
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ hWP]
    calc
      _ = A * (H * V) := by ring
      _ ≤ A * (w * P) := by gcongr; linarith
  · rw [div_le_iff₀ hWP]
    calc
      _ ≤ D * (2 * w) * P := by gcongr; linarith
      _ = _ := by ring
  · rw [div_mul_eq_mul_div, le_div_iff₀ hWP, one_mul]
    have h := mul_le_mul_of_nonneg_right hd (show 0 ≤ w + 1 by positivity)
    have hbig : w ≤ D * (w + 1) := by linarith
    have haux : w ≤ D * (w + 1) * V := by
      simpa using mul_le_mul hbig hv zero_le_one (by positivity)
    exact mul_le_mul_of_nonneg_right haux hP.le
  · rw [div_mul_cancel₀ _ hWP.ne']
    exact one_le_mul_of_one_le_of_one_le ha hv

private theorem duration {c w P H C V Y : ℝ} (hc : 0 < c)
    (hp : 0 < P) (hh : 0 ≤ H) (hw' : w ≤ 2 * (1 + H)) (hC : 0 ≤ C)
    (hv : 1 ≤ V) (hy : 1 ≤ Y) (hb : 1 ≤ c * (w * P)) (hp' : 1 ≤ P) :
    1 + C * V * Y / c ≤ (1 + H) * ((1 + 2 * C) * V * Y * P) := by
  have hV : 0 < V := by linarith
  have hY : 0 < Y := by linarith
  have hb' : C * V * Y / c ≤ C * V * Y * (w * P) := by
    rw [div_le_iff₀ hc]
    linarith only [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ C * V * Y)]
  have hvyp := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hv hy) hp'
  have hunit := one_le_mul_of_one_le_of_one_le (show 1 ≤ 1 + H by linarith) hvyp
  calc
    _ ≤ (1 + H) * (V * Y * P) + C * V * Y * (w * P) := add_le_add hunit hb'
    _ ≤ (1 + H) * (V * Y * P) + C * V * Y * (2 * (1 + H) * P) := by gcongr
    _ = _ := by ring

private theorem coarseCost {A B B₀ G c H r C V R N : ℝ} {q p : ℕ}
    (hR : 1 ≤ R) (hV : 1 ≤ V) (hH : 0 ≤ H) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hB' : B ≤ B₀ * (V * R)) (hN : 1 ≤ N) (hN' : N ≤ 9 * (V * R))
    (hr : 0 < r) (hG : 0 ≤ G) (hdisc : c * H ≤ A) (hret : 1 ≤ r * N ^ p)
    (hcost : G ≤ (1 + H) * ((1 + 2 * C) * V * (1 + R)^q * N^p)) :
    exp (c * H) * (B / r) * exp B * G ≤
      (1 + H) * exp ((A + 2 * B₀ + 2 * C + 1 + q + 18 * p) * V * R) := by
  have hv : 0 < V := by linarith
  have ht : 0 < R := by linarith
  have hn : 0 < N := by linarith
  have hX := one_le_mul_of_one_le_of_one_le hV hR
  have hAX : c * H ≤ A * (V * R) := by nlinarith
  have hb : B / r ≤ exp B * exp (p * N) := by
    have hb' : B / r ≤ B * N^p := by
      rw [div_le_iff₀ hr]
      linarith only [mul_le_mul_of_nonneg_left hret hB]
    apply hb'.trans
    rw [exp_nat_mul]
    have hx : B ≤ exp B := by linarith [Real.add_one_le_exp B]
    have hy : N ≤ exp N := by linarith [Real.add_one_le_exp N]
    gcongr
  have hg : G ≤ (1 + H) * (exp (2 * C) * exp V * exp (q * R) * exp (p * N)) := by
    apply hcost.trans
    rw [exp_nat_mul, exp_nat_mul]
    have hx : 1 + 2 * C ≤ exp (2 * C) := by linarith [Real.add_one_le_exp (2 * C)]
    have hy : V ≤ exp V := by linarith [Real.add_one_le_exp V]
    have hz : 1 + R ≤ exp R := by linarith [Real.add_one_le_exp R]
    have hn' : N ≤ exp N := by linarith [Real.add_one_le_exp N]
    gcongr
  have hbudget : c * H + (B + p * N) + B + (2 * C + V + q * R + p * N) ≤
      (A + 2 * B₀ + 2 * C + 1 + q + 18 * p) * V * R := by
    have hVX : V ≤ V * R := by nlinarith
    have hRX : R ≤ V * R := by nlinarith
    linarith only [hAX, hB', hVX, mul_le_mul_of_nonneg_left hX hC,
      mul_le_mul_of_nonneg_left hN' (Nat.cast_nonneg (α := ℝ) p),
      mul_le_mul_of_nonneg_left hRX (Nat.cast_nonneg (α := ℝ) q)]
  calc
    _ ≤ exp (c * H) * (exp B * exp (p * N)) * exp B *
        ((1 + H) * (exp (2 * C) * exp V * exp (q * R) * exp (p * N))) := by gcongr
    _ = (1 + H) * exp (c * H + (B + p * N) + B + (2 * C + V + q * R + p * N)) := by
      simp only [exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hbudget) (by positivity)

/-- Section 3. For the two actual factorial switch rates, a polynomial upper
bound C V(1+R)^q on the total original rate suffices. Choose the common
loss M and the onset X before the volume, duration or radius. The coefficient
G uses this polynomial upper envelope for the supremum in the first switch. -/
theorem uniform_onset (q d : ℕ) (C C₀ ζ : ℝ) (hq : 1 ≤ q) (hC : 0 ≤ C) (hz : 0 < ζ) :
    ∃ M X : ℝ, 1 ≤ X ∧ ∀ V H R : ℝ, 1 ≤ V → 0 ≤ H → X ≤ R →
      let w : ℝ := ⌈1 + H⌉₊
      let N : ℝ := ⌈8 * R * V⌉₊
      let K := ⌊R * V + q⌋₊
      let c := (Nat.factorial (2*q+1) : ℝ) * V / (w * N^(2*q))
      let r := (Nat.factorial (2*q) : ℝ) * (w + 1) * V / (w * N^(2*q))
      let B := r + K + d * (R * V)
      let G := 1 + C * V * (1 + R)^q / c
      0 < c ∧ 0 < r ∧ 0 < G ∧
      (∀ lam : ℝ, lam ≤ C * V * (1 + R)^q → lam + c ≤ c * G) ∧
      B / (R * V) ≤ R ∧
      exp (c*H) * (B/r) * exp B * G ≤ (1 + H) * exp (M * V * R) ∧
      8 * C₀ ≤ ζ * R ∧ 2 * M ≤ ζ * log R := by
  let A : ℝ := Nat.factorial (2*q+1)
  let D : ℝ := Nat.factorial (2*q)
  let B₀ : ℝ := 2 * D + 1 + q + d
  let M : ℝ := A + 2 * B₀ + 2 * C + 1 + q + 18 * ((2*q : ℕ) : ℝ)
  let X := max (max 1 B₀) (max (8 * C₀ / ζ) (exp (2 * M / ζ)))
  have hX : 1 ≤ X := le_trans (le_max_left 1 B₀) (le_max_left _ _)
  refine ⟨M, X, hX, ?_⟩
  intro V H R hV hH hR w N K c r B G
  have hA : 1 ≤ A := by
    unfold A
    exact_mod_cast (show 1 ≤ Nat.factorial (2*q+1) from Nat.factorial_pos _)
  have hD : 1 ≤ D := by
    unfold D
    exact_mod_cast (show 1 ≤ Nat.factorial (2*q) from Nat.factorial_pos _)
  have hr := hX.trans hR
  have hv : 0 < V := by linarith
  have hr' : 0 < R := by linarith
  have ht := one_le_mul_of_one_le_of_one_le hV hr
  have hw : 1 + H ≤ w := Nat.le_ceil _
  have hw' : w ≤ 2 * (1 + H) := by
    have he : w < 1 + H + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hN : 8 * R * V ≤ N := Nat.le_ceil _
  have hN' : N ≤ 9 * (V * R) := by
    have he : N < 8 * R * V + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hNV : V ≤ N := by nlinarith
  have hN1 := hV.trans hNV
  have hP : V ≤ N^(2*q) := hNV.trans (le_self_pow₀ hN1 (by omega))
  have hw0 : 0 < w := by linarith
  have hn0 : 0 < N := by linarith
  have hc : 0 < c := div_pos (mul_pos (by linarith : 0 < A) hv) (by positivity)
  have hrev : 0 < r :=
    div_pos (mul_pos (mul_pos (by linarith : 0 < D) (by positivity)) hv) (by positivity)
  have hg : 0 < G := by dsimp [G]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨hdisc, hret, hret', hfwd⟩ := switches hA hD hV hH hw hP
  have hrev' : r ≤ 2 * D := hret
  have hk : (K : ℝ) ≤ R * V + q := Nat.floor_le (by positivity)
  have hB' : B ≤ B₀ * (V * R) := by
    unfold B B₀
    linarith only [hk, hrev', mul_le_mul_of_nonneg_left ht (show 0 ≤ D by linarith),
      mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) q)]
  obtain ⟨hx1, hx2⟩ := max_le_iff.mp hR
  obtain ⟨hx3, hx4⟩ := max_le_iff.mp hx2
  refine ⟨hc, hrev, hg, ?_, ?_, ?_, ?_, ?_⟩
  · intro l hl
    unfold G
    rw [mul_add, mul_one, mul_div_cancel₀ _ hc.ne']
    linarith
  · apply (div_le_iff₀ (mul_pos hr' hv)).mpr
    linarith only [hB', mul_le_mul_of_nonneg_right (max_le_iff.mp hx1).2
      (show 0 ≤ V * R by positivity)]
  · have hcost := duration hc (show 0 < N^(2*q) by positivity) hH hw' hC hV
      (show 1 ≤ (1 + R)^q from one_le_pow₀ (by linarith)) hfwd (hV.trans hP)
    exact coarseCost hr hV hH hC (by linarith : 0 ≤ A) hB hB' hN1 hN'
      hrev hg.le hdisc hret' hcost
  · rw [mul_comm ζ]
    exact (div_le_iff₀ hz).mp hx3
  · rw [mul_comm ζ]
    exact (div_le_iff₀ hz).mp ((le_log_iff_exp_le hr').mpr hx4)

end SharpTailsProofs

end
