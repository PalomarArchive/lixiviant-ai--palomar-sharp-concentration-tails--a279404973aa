module

public import SharpTails.Glue
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset Real

/-- Finite price selection input from Section 7. At most M labels occupy
each unit cube. Perturb one count by r, with |r| at most half the padding L+L.
Any label within X of the best perturbed score must fit the perturbed log counts
to the tolerance η(z) times X. A is the score before perturbation. -/
def fittedPrices {d P : Type} [Fintype d] [Fintype P] (S : Set (d → ℕ)) (A : P → (d → ℕ) → ℝ)
    (Z : P → d → ℝ) (η : P → ℝ) (M : ℕ) (X L : ℝ) : Prop :=
  (∀ v : d → ℤ, (univ.filter (fun z => ∀ t, ⌊Z z t⌋ = v t)).card ≤ M) ∧
  ∀ l ∈ S, ∀ u : d, ∀ r : ℝ, |r| ≤ L → ∀ z : P,
    (∀ p, A p l + r * Z p u ≤ A z l + r * Z z u + X) →
    |log ((l u : ℝ) + 2*L + r) - X * Z z u| ≤ η z * X

private theorem cube_bound {d P : Type} [Fintype d] [Fintype P]
    (Z : P → d → ℝ) (M j : ℕ) (m : P) (T : Finset P)
    (hbox : ∀ v : d → ℤ, (univ.filter (fun z => ∀ t, ⌊Z z t⌋ = v t)).card ≤ M)
    (hT : ∀ z ∈ T, ∀ t, |Z z t - Z m t| < (j : ℝ) + 1) :
    (T.card : ℝ) ≤ exp (((j : ℝ) + 1) * (M + 2 * (Fintype.card d : ℝ))) := by
  classical
  let enc (z : P) (t : d) : Fin (2*j+3) :=
    ⟨min (2*j+2) (⌊Z z t⌋ - ⌊Z m t⌋ + (j : ℤ) + 1).toNat, by omega⟩
  let dec (v : d → Fin (2*j+3)) (t : d) : ℤ := (v t).val + ⌊Z m t⌋ - j - 1
  have hinv (z : P) (hz : z ∈ T) (t : d) : ⌊Z z t⌋ = dec (enc z) t := by
    obtain ⟨lo, hi⟩ := abs_lt.mp (hT z hz t)
    have h₁ : ⌊Z z t⌋ - ⌊Z m t⌋ < (j : ℤ) + 2 := by
      have h' : (⌊Z z t⌋ : ℝ) - (⌊Z m t⌋ : ℝ) < j + (2 : ℝ) := by
        linarith [Int.floor_le (Z z t), Int.lt_floor_add_one (Z m t)]
      exact_mod_cast h'
    have h₂ : ⌊Z m t⌋ - ⌊Z z t⌋ < (j : ℤ) + 2 := by
      have h' : (⌊Z m t⌋ : ℝ) - (⌊Z z t⌋ : ℝ) < j + (2 : ℝ) := by
        linarith [Int.floor_le (Z m t), Int.lt_floor_add_one (Z z t)]
      exact_mod_cast h'
    dsimp only [dec, enc]
    omega
  have hcard : T.card ≤ (2*j+3) ^ Fintype.card d * M := by
    rw [card_eq_sum_card_fiberwise (f := enc) (t := univ) (fun _ _ => mem_univ _)]
    calc
      _ ≤ ∑ _ : d → Fin (2*j+3), M := by
        refine sum_le_sum fun v _ => le_trans (card_le_card ?_) (hbox (dec v))
        intro z hz
        obtain ⟨hz, hv⟩ := mem_filter.mp hz
        rw [← hv]
        exact mem_filter.mpr ⟨mem_univ _, hinv z hz⟩
      _ = _ := by simp
  have hpow : (2*(j : ℝ)+3) ≤ exp (2*(j+1 : ℝ)) := by
    linarith [add_one_le_exp (2*(j+1 : ℝ))]
  have hM : (M : ℝ) ≤ exp (((j : ℝ)+1)*M) := by
    nlinarith [add_one_le_exp (((j : ℝ)+1)*M), Nat.cast_nonneg (α := ℝ) j,
      Nat.cast_nonneg (α := ℝ) M]
  calc
    _ ≤ (2*(j : ℝ)+3)^Fintype.card d * (M : ℝ) := by exact_mod_cast hcard
    _ ≤ exp (2*(j+1 : ℝ))^Fintype.card d * exp (((j : ℝ)+1)*M) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hpow _) hM (by positivity) (by positivity)
    _ = _ := by rw [← exp_nat_mul, ← exp_add]; congr 1; ring

private theorem log_span (a b p : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≤ b * exp p) (hba : b ≤ a * exp p) : |log a - log b| ≤ p := by
  have h := log_le_log ha hab
  have g := log_le_log hb hba
  rw [log_mul hb.ne' (exp_pos _).ne', log_exp] at h
  rw [log_mul ha.ne' (exp_pos _).ne', log_exp] at g
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem movement (a L r X z u ρ τ : ℝ) (ha : 0 ≤ a) (hL : 1 ≤ L)
    (hr : |r| ≤ L) (hX : 2 ≤ X) (hρ : ρ ≤ 1/4) (hτ : τ ≤ 1/4)
    (h1 : |log (a + 2*L) - X * z| ≤ ρ * X)
    (h2 : |log (a + 2*L+r) - X * u| ≤ τ * X) : |u - z| ≤ 1 := by
  obtain ⟨lo, hi⟩ := abs_le.mp hr
  have hh : 2 ≤ exp (X/2) := by linarith [add_one_le_exp (X/2)]
  have h3 := log_span (a + 2*L) (a + 2*L+r) (X/2) (by linarith) (by linarith)
    (by nlinarith) (by nlinarith)
  obtain ⟨u1, v1⟩ := abs_le.mp h1
  obtain ⟨u2, v2⟩ := abs_le.mp h2
  obtain ⟨u3, v3⟩ := abs_le.mp h3
  apply le_of_mul_le_mul_left _ (show 0 < X by linarith)
  rw [← abs_of_pos (show 0 < X by linarith), ← abs_mul]
  rw [abs_of_pos (show 0 < X by linarith)]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private theorem deficit {d P : Type} [Fintype d] [Fintype P] [Nonempty P]
    {A : P → (d → ℕ) → ℝ} {Z : P → d → ℝ} {η : P → ℝ}
    {X L : ℝ} {M : ℕ} {S : Set (d → ℕ)}
    (fit : fittedPrices S A Z η M X L) (hX : 2 ≤ X) (hL : 1 ≤ L)
    (hη : ∀ z, η z ≤ 1/4) (l : d → ℕ) (hl : l ∈ S) (m : P)
    (hmax : ∀ z, A z l ≤ A m l) (z : P) (u : d) :
    L * (|Z z u - Z m u| - 1) ≤ A m l - A z l := by
  have H (s : ℝ) (hs : |s| = 1) :
      L * (s * Z z u - s * Z m u - 1) ≤ A m l - A z l := by
    have hr : |L * s| ≤ L := by rw [abs_mul, hs, mul_one, abs_of_pos (by linarith : 0 < L)]
    obtain ⟨p, _, hp⟩ := exists_max_image univ (fun q => A q l + L * s * Z q u) univ_nonempty
    have hp' (q) : A q l + L * s * Z q u ≤ A p l + L * s * Z p u := hp q (mem_univ q)
    have h₂ := fit.2 l hl u _ hr p (fun q => by linarith [hp' q])
    have h₁ := fit.2 l hl u 0 (by rw [abs_zero]; linarith) m
      (fun q => by linarith [hmax q])
    rw [add_zero] at h₁
    have hmove := movement _ _ _ _ _ _ _ _ (by positivity) hL hr hX (hη m) (hη p) h₁ h₂
    apply price_gap (fun y => A y l) (fun y => s * Z y u) m p z L (by linarith) (hmax p)
    · simpa only [mul_assoc] using hp' z
    · rw [← mul_sub]
      apply le_trans (le_abs_self _)
      rw [abs_mul, hs, one_mul]
      exact hmove
  rcases le_total (Z m u) (Z z u) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    simpa using H 1 (by simp)
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have g := H (-1) (by simp)
    linarith

/-- **Section 7, from near fit to global control.** For each stock select a
maximizing label m and group prices in shells n. Their coordinate distances
from the winner are below n+1, their score deficits are at least L(n−1),
and shell sizes have a common exponential bound independent of the stock
and total label count. Near labels fit log(l+1) after doubling the tolerances.
The fitted finite family itself is supplied. -/
theorem selection_bounds {d P : Type} [Fintype d] [Fintype P] [Nonempty d] [Nonempty P]
    {A : P → (d → ℕ) → ℝ} {Z : P → d → ℝ} {η : P → ℝ}
    {X L : ℝ} {M : ℕ} {S : Set (d → ℕ)}
    (fit : fittedPrices S A Z η M X L) (hX : 2 ≤ X) (hL : 1 ≤ L)
    (hη : ∀ z, η z ≤ 1/4) (hpad : ∀ z, 2*L ≤ exp (η z * X)) :
    ∃ (m : (d → ℕ) → P) (n : (d → ℕ) → P → ℕ), ∀ l ∈ S,
      (∀ z, A z l ≤ A (m l) l) ∧
      (∀ z t, |Z z t - Z (m l) t| < (n l z : ℝ) + 1) ∧
      (∀ j : ℕ, ((univ.filter (fun z => n l z = j)).card : ℝ) ≤
        exp (((j : ℝ) + 1) * (M + 2 * (Fintype.card d : ℝ)))) ∧
      (∀ z, L * ((n l z : ℝ) - 1) ≤ A (m l) l - A z l) ∧
      ∀ z, A (m l) l - A z l ≤ X →
        ∀ t, |log (l t + 1 : ℝ) - X * Z z t| ≤ 2 * (η z * X) := by
  have hm : ∀ l, ∃ p, ∀ z, A z l ≤ A p l := by
    intro l
    obtain ⟨m, _, h⟩ := exists_max_image univ (fun p => A p l) univ_nonempty
    exact ⟨m, fun z => h z (mem_univ _)⟩
  obtain ⟨m, hmax⟩ := Classical.axiomOfChoice hm
  let D (l : d → ℕ) (z : P) (t : d) := |Z z t - Z (m l) t|
  have hu : ∀ y : (d → ℕ) × P, ∃ u, ∀ t, D y.1 y.2 t ≤ D y.1 y.2 u := by
    intro y
    obtain ⟨u, _, h⟩ := exists_max_image univ (D y.1 y.2) univ_nonempty
    exact ⟨u, fun t => h t (mem_univ _)⟩
  obtain ⟨u, hdist⟩ := Classical.axiomOfChoice hu
  let n (l : d → ℕ) (z : P) := ⌊D l z (u (l,z))⌋₊
  have close (l : d → ℕ) (z : P) (t : d) : D l z t < (n l z : ℝ) + 1 :=
    lt_of_le_of_lt (hdist (l,z) t) (Nat.lt_floor_add_one _)
  refine ⟨m, n, ?_⟩
  intro l hl
  refine ⟨hmax l, close l, ?_, ?_, ?_⟩
  · intro j
    apply cube_bound Z M j (m l) _ fit.1
    intro z hz t
    rw [← (mem_filter.mp hz).2]
    exact close l z t
  · intro z
    apply le_trans _ (deficit fit hX hL hη l hl (m l) (hmax l) z (u (l,z)))
    exact mul_le_mul_of_nonneg_left (sub_le_sub (Nat.floor_le (abs_nonneg _)) le_rfl) (by linarith)
  · intro z hz t
    have h := fit.2 l hl t 0 (by rw [abs_zero]; linarith) z
      (fun q => by linarith [hmax l q])
    rw [add_zero] at h
    have ht : 0 ≤ (l t : ℝ) := by positivity
    have hf := log_span (l t + 1 : ℝ) (l t + 2*L : ℝ) (η z * X)
      (by positivity) (by linarith) (by nlinarith [hpad z]) (by nlinarith [hpad z])
    exact abs_le.mpr ⟨by linarith [(abs_le.mp h).1, (abs_le.mp hf).1],
      by linarith [(abs_le.mp h).2, (abs_le.mp hf).2]⟩

end SharpTailsProofs
