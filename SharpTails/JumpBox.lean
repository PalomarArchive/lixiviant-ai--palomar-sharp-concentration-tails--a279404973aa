module

public import SharpTails.JumpModes
public import SharpTails.JumpEvent

/-! One bounded coefficient box for the whole lifted network. -/

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset Real

theorem jump_recover_row {I : Type} {d : ℕ} {V : ℝ} (hv : 0 < V)
    (x : Fin d → ℕ) (y : I → Fin d → ℕ) (lo hi : I → ℝ)
    (hlh : ∀ i, lo i ≤ hi i) (rate : (Fin d → ℕ) → I → ℝ)
    (h : ∀ u i, jumpRate V y lo u i ≤ rate u i ∧ rate u i ≤ jumpRate V y hi u i) :
    ∃ k : I → ℝ, (∀ i, lo i ≤ k i ∧ k i ≤ hi i) ∧ ∀ i, jumpRate V y k x i = rate x i := by
  have hs (i : I) : ∃ t : ℝ, (lo i ≤ t ∧ t ≤ hi i) ∧ t * jumpScale V x (y i) = rate x i := by
    obtain ⟨hl, hu⟩ := h x i
    unfold jumpRate at hl hu
    rcases (jumpScale_nonneg hv x (y i)).eq_or_lt with he | he
    · refine ⟨lo i, ⟨le_rfl, hlh i⟩, ?_⟩
      rw [← he, mul_zero] at hl hu ⊢
      exact le_antisymm hl hu
    · exact ⟨_, ⟨(le_div_iff₀ he).mpr hl, (div_le_iff₀ he).mpr hu⟩, div_mul_cancel₀ _ he.ne'⟩
  choose k h₁ h₂ using hs
  exact ⟨k, h₁, h₂⟩

theorem jump_log_box (q : ℕ) (α C : ℝ) (hα : 0 < α) (hC : 1 ≤ C) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ a b : ℝ, α ≤ a → a ≤ C →
      1/(2 : ℝ)^(2*q) ≤ b → b ≤ 2^q → exp (-r) ≤ a/b ∧ a/b ≤ exp r := by
  let L := α / 2^q
  let U := C / (1/(2 : ℝ)^(2*q))
  let r := max 0 (max (-log L) (log U))
  have h₁ : -log L ≤ r := le_trans (le_max_left _ _) (le_max_right _ _)
  have h₂ : log U ≤ r := le_trans (le_max_right _ _) (le_max_right _ _)
  have hL : 0 < L := by unfold L; positivity
  have hU : 0 < U := by unfold U; positivity
  refine ⟨r, le_max_left _ _, ?_⟩
  intro a b ha hA hb hB
  have hpos : 0 < b := lt_of_lt_of_le (by positivity) hb
  constructor
  · apply ((le_log_iff_exp_le hL).mp (by linarith only [h₁] : -r ≤ log L)).trans
    exact div_le_div₀ (hα.le.trans ha) ha hpos hB
  · apply le_trans _ ((log_le_iff_le_exp hU).mp h₂)
    exact div_le_div₀ (by linarith) hA (by positivity) hb

theorem jump_coeff_box {I : Type} {d q N Z m : ℕ} {V R α C r : ℝ}
    (hq : 1 ≤ q) (hα : α ≤ 1) (hC : 1 ≤ C)
    (hr : 0 ≤ r)
    (hbox : ∀ a b : ℝ, α ≤ a → a ≤ C →
      1/(2 : ℝ)^(2*q) ≤ b → b ≤ 2^q → exp (-r) ≤ a/b ∧ a/b ≤ exp r)
    (hV : 1 ≤ V) (hR : 1 ≤ R) (hqR : (q : ℝ) ≤ R)
    (hN : N = ⌈8 * R * V⌉₊) (hZ : Z = ⌈(N : ℝ)^2/V⌉₊) (hm : m ≤ ⌊R * V + q⌋₊)
    (y : I → Fin d → ℕ) (hy : ∀ i, countStock (y i) ≤ q)
    (k : I → ℝ) (hk : ∀ i, α ≤ k i ∧ k i ≤ C) :
    ∀ e, exp (-r) ≤ jumpCoeffs q N Z m V y k e ∧ jumpCoeffs q N Z m V y k e ≤ exp r := by
  have h (a : ℝ) (i : ℕ) (ha : α ≤ a) (hb : a ≤ C) (hi : i ≤ q) :=
    hbox a _ ha hb (reserveCorr_bounds hV hR hqR hN hZ hm hi).1
      (reserveCorr_bounds hV hR hqR hN hZ hm hi).2
  intro e
  rcases e with i | j | j | m'
  · exact h _ _ (hk i).1 (hk i).2 (hy i)
  · exact h _ _ hα hC hq
  · exact h _ 0 hα hC (Nat.zero_le _)
  · exact ⟨exp_le_one_iff.mpr (by linarith), one_le_exp_iff.mpr hr⟩

/- The terminal test interface. Writing every label is harmless because
a vanishing falling factorial annuls a disabled label. -/
def JumpFullTest {d E : Type} [Fintype d] [Fintype E]
    (a b : E → d → ℕ) (i j : E → ℕ) (r θ : ℝ) : Prop :=
  ∃ X₀ : ℝ, ∀ X ≥ X₀, ∃ f : (d → ℕ) → ℝ, (∀ x, 0 < f x) ∧
    ∀ x, ∀ k : E → ℝ, (∀ e, exp (-r) ≤ k e ∧ k e ≤ exp r) →
      factorialRow (fun _ => univ) a b i j X (θ*X) k x f ≤ 0

theorem jump_rows_from_test {I : Type} [Fintype I] {d : ℕ}
    (q : ℕ) (y z : I → Fin d → ℕ) (lo hi : I → ℝ) (α C θ : ℝ)
    (hq : 1 ≤ q) (hy : ∀ i, countStock (y i) ≤ q) (hz : ∀ i, countStock (z i) ≤ q)
    (ha : 0 < α) (ha' : α ≤ 1) (hC : 1 ≤ C)
    (hk : ∀ i, α ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ C)
    (tests : ∀ r : ℝ, 0 ≤ r →
      JumpFullTest (jumpLiftA q y) (jumpLiftB q z) jumpLiftIn jumpLiftOut r θ) :
    ∃ R₀ : ℝ, ∀ V R H : ℝ, 1 ≤ V → R₀ ≤ R → 0 ≤ H → JumpRows q y z lo hi V R H θ := by
  obtain ⟨r, hr, hbox⟩ := jump_log_box q α C ha hC
  obtain ⟨X₀, ht⟩ := tests r hr
  refine ⟨max (q : ℝ) (exp X₀), ?_⟩
  intro V R H hV hR hH
  obtain ⟨hqR, hx⟩ := max_le_iff.mp hR
  have hR' : 1 ≤ R := le_trans (by exact_mod_cast hq) hqR
  have hrpos : 0 < R := by linarith
  have hv : 0 < V := by linarith
  obtain ⟨f, hf, htest⟩ := ht (log R) ((le_log_iff_exp_le hrpos).mpr hx)
  let N := ⌈8*R*V⌉₊
  let Z := ⌈(N : ℝ)^2/V⌉₊
  let w := ⌈1+H⌉₊
  have hw : 1 ≤ w := by
    have : 1 + H ≤ (w : ℝ) := Nat.le_ceil _
    exact_mod_cast (show (1 : ℝ) ≤ w by linarith)
  have hcorr (x : Fin d → ℕ) (h : countStock x ≤ ⌊R*V+q⌋₊)
      (i : ℕ) (hi' : i ≤ q) : 0 < jumpCorr q N Z (countStock x) i V :=
    lt_of_lt_of_le (by positivity) (reserveCorr_bounds hV hR' hqR rfl rfl h hi').1
  have hrow (x : Fin d → ℕ) (h : countStock x ≤ ⌊R*V+q⌋₊) (m : Bool) (k : I → ℝ)
      (hcoeff : ∀ i, lo i ≤ k i ∧ k i ≤ hi i) :=
    htest (jumpStock q N Z w m x) (jumpCoeffs q N Z (countStock x) V y k)
      (jump_coeff_box hq ha' hC hr hbox hV hR' hqR rfl rfl h y hy k
        (fun i => ⟨(hk i).1.trans (hcoeff i).1, (hcoeff i).2.trans (hk i).2.2⟩))
  refine ⟨fun x => f (jumpStock q N Z w true x), fun x => f (jumpStock q N Z w false x),
    fun x => hf _, fun x => hf _, ?_, ?_⟩
  · intro rate hrate x h
    obtain ⟨k, hcoeff, he⟩ := jump_recover_row hv x y lo hi (fun i => (hk i).2.1) rate hrate
    have hn := reserveRoom hV hR' hqR (show N = _ from rfl) h
    have hs := jump_simulated x y z k (log R) (θ*log R) f hn.1 hy hz hw hv
      (hv.trans_le hn.2.1) (hcorr x h) (hrow x h true k hcoeff)
    dsimp only at hs
    unfold drift at hs
    simp_rw [he] at hs
    exact hs
  · intro x h
    have hn := reserveRoom hV hR' hqR (show N = _ from rfl) h
    exact jump_reset x y z lo _ f hn.1 hq hw hv (hv.trans_le hn.2.1) hrpos (hcorr x h)
      (hrow x h false lo (fun i => ⟨le_rfl, (hk i).2.1⟩))

end SharpTailsProofs

end
