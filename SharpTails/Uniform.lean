module

public import SharpTails.Affine

/-!
# A cutoff independent of the conserved stock

The global affine comparison with a fixed relative slack ρ allows half-padding
(1 + 1/ρ) X, linear in the log pressure X. The truncation integer can depend on
the stock bound. The pressure threshold cannot.
-/

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset Real

private theorem retained_prices {d P : Type} [Fintype d] (R : P → d → ℝ) (M m : ℕ)
    (hn : ∀ z t, 0 ≤ R z t)
    (box : ∀ v : d → ℝ, ∃ U : Finset P, U.card ≤ M ∧
      ∀ z, (∀ t, v t - 1 < R z t ∧ R z t ≤ v t) → z ∈ U) :
    ∃ T : Finset P, (∀ z, z ∈ T ↔ ∀ t, R z t ≤ (m : ℝ)+1) ∧
      ∀ v : d → ℝ, (univ.filter (fun z : T => ∀ t,
        v t - 1 < R z t ∧ R z t ≤ v t)).card ≤ M := by
  classical
  obtain ⟨U, hU⟩ := Classical.axiomOfChoice box
  let W := (univ : Finset (d → Fin (m+2))).biUnion (fun v => U (fun t => (v t).val))
  let T := W.filter (fun z => ∀ t, R z t ≤ (m : ℝ)+1)
  refine ⟨T, fun z => ⟨fun h => (mem_filter.mp h).2, ?_⟩, ?_⟩
  · intro h
    refine mem_filter.mpr ⟨mem_biUnion.mpr ?_, h⟩
    have hu (t : d) : ⌈R z t⌉₊ ≤ m+1 := Nat.ceil_le.mpr (by exact_mod_cast h t)
    let v (t : d) : Fin (m+2) := ⟨⌈R z t⌉₊, Nat.lt_succ_of_le (hu t)⟩
    refine ⟨v, mem_univ _, (hU _).2 z ?_⟩
    intro t
    dsimp only [v]
    exact ⟨by linarith [Nat.ceil_lt_add_one (hn z t)], Nat.le_ceil _⟩
  · intro v
    apply le_trans _ (hU v).1
    refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro z hz
    exact (hU v).2 z (mem_filter.mp hz).2

private theorem uniform_sizes (x₀ α θ ρ r A D : ℝ) (p e : ℕ)
    (ha : 0 < α) (ht : 0 < θ) (hρ : 0 < ρ) (hd : 0 ≤ D) :
    ∃ Y : ℝ, ∀ X ≥ Y,
      x₀ ≤ X ∧ 2 ≤ X ∧ 3*(A*X+D) ≤ θ*X*X ∧ (e : ℝ) ≤ exp X ∧
      ∃ L : ℝ, X ≤ L ∧ X ≤ ρ*L ∧ (p : ℝ)+1 ≤ 2*L ∧
        2*L ≤ exp (α*X) ∧ r ≤ 2*(α*X) := by
  let B := 1 + 1/ρ
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  refine ⟨max (max (max x₀ 2) (max (p : ℝ) e))
    (max (3*(A+D)/θ) (max (8*B/(α*α)) (r/α))), ?_⟩
  intro X h
  obtain ⟨h1, h2⟩ := max_le_iff.mp h
  obtain ⟨hx, hn⟩ := max_le_iff.mp h1
  obtain ⟨hx₀, hx₂⟩ := max_le_iff.mp hx
  obtain ⟨hp, he⟩ := max_le_iff.mp hn
  obtain ⟨ha₁, hb⟩ := max_le_iff.mp h2
  obtain ⟨hb₁, hr⟩ := max_le_iff.mp hb
  have hpos : 0 < X := by linarith
  have hl : X ≤ B*X := by nlinarith
  refine ⟨hx₀, hx₂, ?_, by linarith [add_one_le_exp X], B*X, hl, ?_, by linarith, ?_, ?_⟩
  · have hbound := (div_le_iff₀ ht).mp ha₁
    nlinarith [mul_le_mul_of_nonneg_right hbound hpos.le]
  · have hc : ρ * B = ρ + 1 := by
      dsimp only [B]
      rw [mul_add, mul_one, mul_div_cancel₀ _ hρ.ne']
    rw [← mul_assoc, hc]
    nlinarith
  · have he₁ : α*X/2 ≤ exp (α*X/2) := by linarith [add_one_le_exp (α*X/2)]
    have he₂ := mul_self_le_mul_self (by positivity) he₁
    rw [← exp_add, show α*X/2 + α*X/2 = α*X by ring] at he₂
    have hbound := (div_le_iff₀ (mul_pos ha ha)).mp hb₁
    linarith [mul_le_mul_of_nonneg_right hbound hpos.le]
  · nlinarith [(div_le_iff₀ ha).mp hr]

private theorem lower_price {d E : Type} [Fintype d]
    (a b : E → d → ℕ) (i j : E → ℕ) (p : ℕ) (X w : ℝ) (Z : d → ℝ)
    (g : (d → ℕ) → ℝ) (l : d → ℕ) (e : E)
    (ha : ∑ t, a e t = p) (hb : ∑ t, b e t = p) :
    reducedDrift a b i j X w Z g l e =
      exp (-(X*p)) * reducedDrift a b i j X w (fun t => Z t + 1) g l e := by
  have hs (v : d → ℕ) (hv : ∑ t, v t = p) :
      ∑ t, (v t : ℝ) * (Z t + 1) = (∑ t, (v t : ℝ) * Z t) + p := by
    have h : ∑ t, (v t : ℝ) = p := by exact_mod_cast hv
    simp_rw [mul_add, mul_one, sum_add_distrib, h]
  dsimp only [reducedDrift]
  rw [hs _ ha, hs _ hb, mul_sub (exp _), ← mul_assoc (exp (-(X*p))),
    ← mul_assoc (exp (-(X*p))), ← exp_add, ← exp_add]
  ring_nf

/-- The active part of Theorem 3.1 at fixed θ, conditional on the uniform
price lemma and affine selection. R is the entire family of nonnegative slopes.
The fit and local estimates are available above the same input threshold x₀.
The price lemma is needed only at nonnegative translates m+1−R. Uniformity in
the stock cutoff k, the finite truncation and the shift to prices down to −1
are consequences. There are no size or truncation conditions on the output. -/
theorem uniform_factorial_test {d E P : Type} [Fintype d] [Nonempty d] [Fintype E]
    (edges : (d → ℕ) → Finset E) (a b : E → d → ℕ) (i j : E → ℕ)
    (active : Set (d → ℕ)) (R : P → d → ℝ) (η : P → ℝ)
    (M p : ℕ) (x₀ θ K r α ρ : ℝ)
    (ht : 0 < θ) (hK : 0 ≤ K) (hr : 0 ≤ r) (ha : 0 < α) (hρ : 0 < ρ)
    (hη : ∀ z, α ≤ η z ∧ η z ≤ 1/4)
    (hsource : ∀ l ∈ active, ∀ e ∈ edges l, a e ≤ l ∧ (∑ t, a e t) = p ∧ (∑ t, b e t) = p)
    (hn : ∀ z t, 0 ≤ R z t)
    (box : ∀ v : d → ℝ, ∃ U : Finset P, U.card ≤ M ∧
      ∀ z, (∀ t, v t - 1 < R z t ∧ R z t ≤ v t) → z ∈ U)
    (selection : ∀ X ≥ x₀, ∃ c : P → ℝ, ∀ Y : d → ℝ, (∀ t, 0 < Y t ∧ Y t ≤ 1) →
      let cost := fun z => c z + ∑ t, R z t * Y t
      ∃ u, (∀ z, cost u ≤ cost z) ∧ ∀ z δ, (∀ t, δ ≤ ρ * Y t) →
        cost z ≤ cost u + δ → ∀ t, |X * R z t + log (Y t)| ≤ η z * X)
    (prices : ∀ X ≥ x₀, ∀ m : ℕ,
      let Z := fun z t => ((m : ℝ) - R z t) + 1
      ∃ F : P → (d → ℕ) → ℝ,
        (∀ l ∈ active, ∀ z u, (∀ t, 0 ≤ Z z t) → (∀ t, 0 ≤ Z u t) →
          ∀ D : ℝ, (∀ t, |Z z t - Z u t| ≤ D) → F z l - F u l ≤ K * X * D) ∧
        ∀ z, (∀ t, 0 ≤ Z z t) → ∃ g : (d → ℕ) → ℝ, ∀ l ∈ active, 0 < g l ∧
          (∀ e ∈ edges l, |reducedDrift a b i j X (θ*X) (Z z) g l e| ≤ exp (F z l + K*X)) ∧
          ∀ c : E → ℝ, (∀ e ∈ edges l, exp (-((2*p+1 : ℝ) * (2 * (η z * X)))) ≤ c e ∧
            c e ≤ exp ((2*p+1 : ℝ) * (2 * (η z * X)))) →
            ∑ e ∈ edges l, c e * reducedDrift a b i j X (θ*X) (Z z) g l e ≤ -exp (F z l - K*X)) :
    ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ k : ℕ, ∃ h : (d → ℕ) → ℝ, ∀ l ∈ active,
      (∑ t, l t) ≤ k → 0 < h l ∧ ∀ κ : E → ℝ,
        (∀ e ∈ edges l, exp (-r) ≤ κ e ∧ κ e ≤ exp r) →
        factorialRow edges a b i j X (θ*X) κ l h ≤ 0 := by
  classical
  obtain ⟨X₀, hs⟩ := uniform_sizes x₀ α θ ρ r (2*(2*p+1 : ℝ)+3*K+1)
    ((M + 2*(Fintype.card d : ℝ))+log 2) p (Fintype.card E) ha ht hρ (by positivity)
  refine ⟨X₀, ?_⟩
  intro X hX k
  obtain ⟨hx, h2, hsize, hcard, L, hL, hbudget, hp, hpad, hcoef⟩ := hs X hX
  have hx' : 0 < X := by linarith
  obtain ⟨c, hfull⟩ := selection X hx
  obtain ⟨m, hm⟩ := exists_nat_gt ((k : ℝ) + 3*L)
  obtain ⟨T, keep, cube⟩ := retained_prices R M m hn box
  obtain ⟨u, _, hu⟩ := hfull (fun _ => 1) (fun _ => ⟨one_pos, le_rfl⟩)
  have hu' := hu u 0 (fun _ => by simpa only [mul_one] using hρ.le) (by simp)
  have : Nonempty T := by
    refine ⟨⟨u, (keep u).mpr ?_⟩⟩
    intro t
    have h := (abs_le.mp (hu' t)).2
    rw [log_one, add_zero] at h
    apply le_of_mul_le_mul_left _ hx'
    nlinarith [(hη u).2, Nat.cast_nonneg (α := ℝ) m]
  let S := {l | l ∈ active ∧ (∑ t, l t) ≤ k}
  let Q := exp (X*m)
  have hstock (l : d → ℕ) (hl : l ∈ S) (t : d) : (l t : ℝ) + 3*L ≤ Q := by
    have ht' : l t ≤ k :=
      (single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (mem_univ t)).trans hl.2
    have hh : (l t : ℝ) ≤ k := by exact_mod_cast ht'
    dsimp only [Q]
    nlinarith [add_one_le_exp (X*m), Nat.cast_nonneg (α := ℝ) m]
  have fit := infinite_to_fitted S R c η T m X L Q ρ M (exp_pos _) (log_exp _)
    hx' (by linarith) hρ.le hbudget (fun z => by linarith [(hη z).2]) hstock
    (fun z => (keep z).mpr) cube hfull
  let Z := fun (z : T) t => (m : ℝ) - R z t
  have hn' (z : T) (t : d) : 0 ≤ Z z t + 1 := by
    dsimp only [Z]
    linarith [(keep z).mp z.property t]
  obtain ⟨F, hlip, hlocal⟩ := prices X hx m
  have result := factorial_test_of_prices edges a b i j S Z
    (fun z => 2*L * (∑ t, Z z t) - Q*c z) (fun z => η z) (fun z l => F z l - X*p)
    M p X (θ*X) L K r h2 (mul_nonneg ht.le hx'.le) hL hK hr hp (fun z => (hη z).2)
    (fun z => hpad.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hη z).1 hx'.le)))
    (fun z => by nlinarith [(hη z).1]) (by linarith)
    (fun l _ => le_trans (Nat.cast_le.mpr (card_le_univ (edges l))) hcard)
    (fun l hl e he => ⟨(hsource l hl.1 e he).1, (hsource l hl.1 e he).2.1⟩)
    fit
  have hLip : ∀ l ∈ S, ∀ z u : T, ∀ D : ℝ, (∀ t, |Z z t - Z u t| ≤ D) →
      F z l - X*p - (F u l - X*p) ≤ K * X * D := by
    intro l hl z v D hd
    rw [sub_sub_sub_cancel_right]
    apply hlip l hl.1 z v (hn' z) (hn' v) D
    intro t
    simpa only [add_sub_add_right_eq_sub] using hd t
  suffices ex : ∃ h : (d → ℕ) → ℝ, (∀ l ∈ S, 0 < h l) ∧
      ∀ l ∈ S, ∀ κ : E → ℝ, (∀ e ∈ edges l, exp (-r) ≤ κ e ∧ κ e ≤ exp r) →
        factorialRow edges a b i j X (θ*X) κ l h ≤ 0 by
    obtain ⟨h, positive, row⟩ := ex
    exact ⟨h, fun l hl hk => ⟨positive l ⟨hl,hk⟩, row l ⟨hl,hk⟩⟩⟩
  apply result hLip
  intro z
  obtain ⟨g, hg⟩ := hlocal z (hn' z)
  refine ⟨g, ?_⟩
  intro l hl
  obtain ⟨hpos, habs, hsum⟩ := hg l hl.1
  have shift (e : E) (he : e ∈ edges l) :=
    lower_price a b i j p X (θ*X) (Z z) g l e (hsource l hl.1 e he).2.1
      (hsource l hl.1 e he).2.2
  refine ⟨hpos, ?_, ?_⟩
  · intro e he
    rw [shift e he, abs_mul, abs_of_pos (exp_pos _),
      show F z l - X*p + K*X = -(X*p) + (F z l + K*X) by ring, exp_add]
    exact mul_le_mul_of_nonneg_left (habs e he) (exp_pos _).le
  intro κ hk
  have h := mul_le_mul_of_nonneg_left (hsum κ hk) (exp_pos (-(X*p))).le
  rw [mul_neg, ← exp_add, mul_sum] at h
  rw [show F z l - X*p - K*X = -(X*p) + (F z l - K*X) by ring]
  apply le_trans _ h
  refine sum_le_sum fun e he => ?_
  rw [shift e he, mul_left_comm]

end SharpTailsProofs
