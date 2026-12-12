module

public import SharpTails.Crossing

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset Real

/-- Total particle count of a nonnegative integer stock. -/
def countStock {d : ℕ} (x : Fin d → ℕ) : ℕ := ∑ i, x i

/-- The tilted E row after restoring death-rate units. Each molecule dies
at rate one, each species is born at rate a, and switching back costs rate r.
At zero the truncated predecessor is multiplied by zero. -/
def ResetGenerator {d : ℕ} (D E : (Fin d → ℕ) → ℝ) (K : ℕ)
    (a r t : ℝ) : Prop :=
  ∀ x, countStock x ≤ K →
    r * D x +
      t * (∑ i, (x i : ℝ) * E (Function.update x i (x i - 1))) +
      (a/t) * (∑ i, E (Function.update x i (x i + 1))) ≤
      (r + countStock x + d*a) * E x

private theorem predecessor {d : ℕ} (x : Fin d → ℕ) (i : Fin d) (hi : 0 < x i) :
    countStock x = countStock (Function.update x i (x i - 1)) + 1 := by
  unfold countStock
  rw [← Finset.sum_erase_add _ _ (mem_univ i),
    ← Finset.sum_erase_add _ (Function.update x i (x i - 1)) (mem_univ i)]
  have h : ∑ j ∈ univ.erase i, Function.update x i (x i - 1) j =
      ∑ j ∈ univ.erase i, x j :=
    sum_congr rfl fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _
  rw [h, Function.update_self]
  omega

/-- Section 3.1. Derive both reset predecessor inequalities and the final
switch estimate from the full immigration, death and switch row. Here B is
the maximum total rate up to K, so the inverse birth cost is B/a. -/
theorem reset_of_generator {d : ℕ} {D E : (Fin d → ℕ) → ℝ} {K : ℕ}
    {a r t B : ℝ} (ha : 0 < a) (hr : 0 < r) (ht : 0 < t)
    (hD : ∀ x, 0 < D x) (hE : ∀ x, 0 < E x)
    (row : ResetGenerator D E K a r t) (bound : r + K + d*a ≤ B) :
    ResetRows countStock 0 E K t B (B/a) ∧
      ∀ x, countStock x ≤ K → D x ≤ (B/r) * E x := by
  have aux (x) (hx : countStock x ≤ K) := (row x hx).trans
    (mul_le_mul_of_nonneg_right (le_trans
      (show r + (countStock x : ℝ) + d*a ≤ r + K + d*a by gcongr) bound) (hE x).le)
  have hp (x : Fin d → ℕ) : 0 ≤ t * (∑ i, (x i : ℝ) *
      E (Function.update x i (x i - 1))) :=
    mul_nonneg ht.le (sum_nonneg fun i _ => mul_nonneg (by positivity) (hE _).le)
  have hb (x : Fin d → ℕ) : 0 ≤ (a/t) * (∑ i, E (Function.update x i (x i + 1))) :=
    mul_nonneg (by positivity) (sum_nonneg fun i _ => (hE _).le)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    funext i
    exact Nat.eq_zero_of_le_zero ((single_le_sum (f := x) (fun j _ => Nat.zero_le _) (mem_univ i)).trans hx.le)
  · intro x h hx
    have hrow := aux x hx
    obtain ⟨i, hi, hi'⟩ := choose_death x
      (fun j => E (Function.update x j (x j - 1))) t (B * E x) h ht
      (by linarith [hb x, mul_pos hr (hD x)])
    exact ⟨_, predecessor x i hi, hi'⟩
  · intro x h hx
    have hex : ∃ i, 0 < x i := by
      by_contra! h0
      simp [countStock, show x = 0 from funext fun i => Nat.eq_zero_of_le_zero (h0 i)] at h
    obtain ⟨i, hi⟩ := hex
    let y := Function.update x i (x i - 1)
    have eq : countStock x = countStock y + 1 := predecessor x i hi
    have idy : Function.update y i (y i + 1) = x := by
      simp [y, Nat.sub_add_cancel hi]
    have h1 : E x ≤ ∑ j, E (Function.update y j (y j + 1)) := by
      have v := single_le_sum (f := fun j => E (Function.update y j (y j + 1)))
        (fun j _ => (hE _).le) (mem_univ i)
      rwa [idy] at v
    have h2 : a/t * E x ≤ B * E y := by
      exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ a/t)).trans
        (by linarith [aux y (by omega), hp y, mul_pos hr (hD y)])
    refine ⟨y, eq, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ ht] at h2
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ ha]
    linarith
  · intro x hx
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]
    linarith [aux x hx, hp x, hb x]


/-- Theorem 2.1, discounted certificate. For a finite stopped occupation
balance with rates indexed by labels, assume p ≤ exp(c H) times the sum of discounted
boundary weights and p ≤ 1. Assume the two tilted mode inequalities at pressure R, and
the displayed bounds on their rates, start, overshoot and combined costs.
Then the sharp crossing estimate holds. The construction of D and E on
active classes and the probabilistic balance law are external inputs. -/
theorem sharp_crossing {d K N : ℕ} {I : Type} [Fintype I]
    {rate : (Fin d → ℕ) → I → ℝ} {dest : (Fin d → ℕ) → I → (Fin d → ℕ)}
    {D E u v : (Fin d → ℕ) → ℝ} {s : Fin d → ℕ} {A F : Finset (Fin d → ℕ)}
    {V R H θ ζ c r L B C₀ M p : ℝ}
    (hV : 1 ≤ V) (hR : 1 ≤ R) (hH : 0 ≤ H)
    (hz : 0 < ζ) (hz' : ζ < 1) (hθ : 1 - ζ / 4 ≤ θ) (hu : θ ≤ 1)
    (hc : 0 < c) (hr : 0 < r) (hl : 0 < L)
    (occ : Occupation rate dest s A F u v c)
    (raw : p ≤ exp (c*H) * ∑ x ∈ F, v x) (hp : p ≤ 1)
    (hd : ∀ x, 0 < D x) (he : ∀ x, 0 < E x)
    (sim : ∀ x, x ∈ A ∨ x ∈ F → drift rate dest D x + c * (E x - D x) ≤ 0)
    (res : ResetGenerator D E K (R*V) r (exp (θ * log R)))
    (nonneg : ∀ x ∈ F, ∀ i, 0 ≤ rate x i)
    (cap : ∀ x ∈ F, (∑ i, rate x i) + c ≤ c * L)
    (bound : r + K + d*(R*V) ≤ B) (birth : B/(R*V) ≤ R)
    (cost : exp (c*H) * (B/r) * exp B * L ≤ (1+H) * exp (M * V * R))
    (hs : countStock s ≤ K) (start : (countStock s : ℝ) ≤ C₀ * V)
    (hk : V*R ≤ N) (out : ∀ x ∈ F, N ≤ countStock x ∧ countStock x ≤ K)
    (radius : 8 * C₀ ≤ ζ * R) (scale : 2 * M ≤ ζ * log R) :
    p ≤ min 1 ((1+H) * exp (-(1-ζ) * (V * R * log R))) := by
  have hV' : 0 < V := by linarith
  have hR' : 0 < R := by linarith
  have hB : 0 < B := lt_of_lt_of_le (by positivity) bound
  have ht : 1 ≤ exp (θ * log R) :=
    Real.one_le_exp_iff.mpr (mul_nonneg (by linarith) (Real.log_nonneg hR))
  obtain ⟨reset, back⟩ := reset_of_generator (by positivity) hr (exp_pos _) hd he res bound
  have h := crossing_from_rows occ raw reset hd he ht hB (by positivity) (by positivity)
    hl hc hs out (back s hs) (fun x hx => sim x (.inl hx)) (fun x hx => sim x (.inr hx))
    nonneg cap
  refine le_min hp (sharp_exponent hV hR hH hz hz' hθ hu start hk
    (by positivity) birth cost radius scale ?_)
  exact h.trans_eq (by ring)

end SharpTailsProofs
