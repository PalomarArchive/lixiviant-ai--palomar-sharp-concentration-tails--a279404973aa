module

public import SharpTails.Assembly

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset Real

/-- The affine cost at coordinates exp(-X p), restricted to the index set I.
For the whole family use I = univ. -/
def affineCost {d : Type} (I : Finset d) (X : ℝ) (p r : d → ℝ) (c : ℝ) : ℝ :=
  c + ∑ i ∈ I, r i * exp (-X * p i)

private theorem scale_compare {X σ a b : ℝ} (hx : 0 ≤ X) (h : a + σ ≤ b) :
    exp (-X*b) * exp (X*σ) ≤ exp (-X*a) := by
  rw [← exp_add, exp_le_exp]
  nlinarith

private theorem cost_step {d : Type} [Fintype d] (p r : d → ℝ) (a : d)
    (X t h : ℝ) (hr : ∀ i, t + h ≤ r i) (hh : 0 ≤ h) :
    (∑ i, t * exp (-X*p i)) + h * exp (-X*p a) ≤ ∑ i, r i * exp (-X*p i) := by
  have hsum := single_le_sum (f := fun i => h * exp (-X*p i))
    (fun i _ => mul_nonneg hh (exp_pos _).le) (mem_univ a)
  apply le_trans (add_le_add le_rfl hsum)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (hr i) (exp_pos _).le

/-- **Lemma 7.1, joining neighboring families.** For centers t with spacing
in [h,1] and intervening cuts q, use offset increments o(k)−o(k+1) equal
to exp(-X q(k)). Every local family contains its flat slope. A label at j
costing within δ of every competitor, with slopes at least t(j) and local
discount at most a quarter of the offset increment, must have the smallest
input exponent between the two adjacent cuts up to σ, with only the upper
cut at j=0. It remains δ-optimal within its own family. The inequalities
below make the required separation explicit for the given X. -/
theorem periodic_band {d : Type} [Fintype d] (p r : d → ℝ) (a : d) (j : ℕ)
    (family : ℕ → (d → ℝ) → ℝ → Prop) (t q o : ℕ → ℝ) (X σ δ h c : ℝ)
    (hx : 0 ≤ X) (hh : 0 < h) (hh' : h ≤ 1) (hmin : ∀ i, p a ≤ p i)
    (hδ : δ ≤ h/2 * exp (-X*p a))
    (hsep : 4 ≤ h * exp (X*σ)) (hdim : 4*((Fintype.card d : ℝ)+1) ≤ exp (X*σ))
    (hstep : ∀ k, h ≤ t (k+1) - t k ∧ t (k+1) - t k ≤ 1)
    (hcut : ∀ k, t k ≤ q k ∧ q k ≤ t (k+1))
    (hoff : ∀ k, o k - o (k+1) = exp (-X*q k))
    (flat : ∀ k, family k (fun _ => t k) 0)
    (hr : ∀ i, t j ≤ r i) (hc : -exp (-X*q j)/4 ≤ c)
    (near : ∀ k s b, family k s b →
      affineCost univ X p r (o j+c) ≤ affineCost univ X p s (o k+b) + δ) :
    p a ≤ q j + σ ∧ (∀ k, j = k+1 → q k - σ ≤ p a) ∧
      ∀ s b, family j s b → affineCost univ X p r c ≤ affineCost univ X p s b + δ := by
  have flat_cost (k : ℕ) := near k _ _ (flat k)
  unfold affineCost at flat_cost
  refine ⟨?_, ?_, ?_⟩
  · by_contra! hbad
    have hs := scale_compare hx hbad.le
    have hhi : 4*((Fintype.card d : ℝ)+1) * exp (-X*p a) ≤ exp (-X*q j) := by
      rw [mul_comm]
      exact le_trans (mul_le_mul_of_nonneg_left hdim (exp_pos _).le) hs
    have hdiff : (∑ i, t (j+1) * exp (-X * p i)) ≤
        (∑ i, r i * exp (-X * p i)) + Fintype.card d * exp (-X * p a) := by
      have H : ∑ _i : d, exp (-X * p a) = (Fintype.card d : ℝ) * exp (-X * p a) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
      rw [← H, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have hy : exp (-X*p i) ≤ exp (-X*p a) := exp_le_exp.mpr (by nlinarith [hmin i])
      have ht : t (j+1) ≤ r i + 1 := by linarith [(hstep j).2, hr i]
      linarith [mul_le_mul_of_nonneg_right ht (exp_pos (-X * p i)).le]
    linarith [flat_cost (j+1), hoff j, mul_le_mul_of_nonneg_right hh' (exp_pos (-X*p a)).le,
      show 0 ≤ (Fintype.card d : ℝ) * exp (-X*p a) by positivity, exp_pos (-X*p a)]
  · intro k hj
    subst j
    by_contra! hbad
    have hs := scale_compare hx (show p a + σ ≤ q k by linarith)
    have hhi : 4 * exp (-X*q k) ≤ h * exp (-X*p a) := by
      calc
        _ ≤ (h * exp (X*σ)) * exp (-X*q k) :=
          mul_le_mul_of_nonneg_right hsep (exp_pos _).le
        _ = h * (exp (-X*q k) * exp (X*σ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hs hh.le
    have hq : exp (-X*q (k+1)) ≤ exp (-X*q k) :=
      exp_le_exp.mpr (by nlinarith [(hcut k).2, (hcut (k+1)).1])
    have hg := cost_step p r a X (t k) h (fun i => by linarith [hr i, (hstep k).1]) hh.le
    linarith [flat_cost k, hoff k, exp_pos (-X*q k)]
  · intro s b fs
    have := near j s b fs
    unfold affineCost at this ⊢
    linarith

/-- **Lemma 7.1, finite chain of centers.** For any positive radius function ρ,
with no regularity or uniform lower bound, there is a finite strictly increasing
chain from a to b. Consecutive centers have a cut strictly between them lying
strictly inside both prescribed neighborhoods. The reflexive case permits a=b. -/
theorem center_chain (a b : ℝ) (ρ : ℝ → ℝ) (hab : a ≤ b)
    (hρ : ∀ t ∈ Set.Icc a b, 0 < ρ t) :
    Relation.ReflTransGen (fun s t => ∃ q : ℝ, s < q ∧ q < t ∧ q - s < ρ s ∧ t - q < ρ t)
      a b := by
  let R := fun s t => ∃ q : ℝ, s < q ∧ q < t ∧ q - s < ρ s ∧ t - q < ρ t
  let T := {t : ℝ | Relation.ReflTransGen R a t ∧ t ∈ Set.Icc a b}
  have ha : a ∈ T := ⟨.refl, le_rfl, hab⟩
  have ne : T.Nonempty := ⟨a, ha⟩
  have up : b ∈ upperBounds T := fun _ ht => ht.2.2
  let m := sSup T
  have hm : m ∈ Set.Icc a b := ⟨le_csSup ⟨b, up⟩ ha, csSup_le ne up⟩
  have reach : Relation.ReflTransGen R a m := by
    obtain ⟨u, hu, hu'⟩ := exists_lt_of_lt_csSup ne (show m - ρ m < sSup T from
      sub_lt_self _ (hρ m hm))
    rcases (show u ≤ m from le_csSup ⟨b, up⟩ hu).eq_or_lt with he | hlt
    · rw [← he]
      exact hu.1
    obtain ⟨q, hq, hq'⟩ := exists_between
      (show u < min m (u + ρ u) from lt_min hlt (by linarith [hρ u hu.2]))
    have hh := lt_min_iff.mp hq'
    exact hu.1.tail ⟨q, hq, hh.1, by linarith [hh.2], by linarith⟩
  rcases hm.2.eq_or_lt with he | hlt
  · rw [← he]
    exact reach
  obtain ⟨v, hv, hv'⟩ := exists_between
    (show m < min b (m + ρ m) from lt_min hlt (by linarith [hρ m hm]))
  have hh := lt_min_iff.mp hv'
  have hvab : v ∈ Set.Icc a b := ⟨hm.1.trans hv.le, hh.1.le⟩
  obtain ⟨q, hq, hq'⟩ := exists_between
    (show max m (v - ρ v) < v from max_lt hv (sub_lt_self _ (hρ v hvab)))
  have hg := max_lt_iff.mp hq
  have hvT : v ∈ T := ⟨reach.tail ⟨q, hg.1, hq', by linarith [hh.2], by linarith [hg.2]⟩, hvab⟩
  exact (hv.not_ge (le_csSup ⟨b, up⟩ hvT)).elim


/-- **Lemma 7.1, periodic offsets.** With N cuts per unit, the sum over one
period divided by 1−exp(−X) gives exactly the desired successive differences.
Any child offset b between zero and U, shifted by subtracting its flat offset f
in the same interval, leaves a positive full offset bounded by (2N+1) times
the first exponential when 4U does not exceed that exponential. -/
theorem periodic_offsets (q : ℕ → ℝ) (N : ℕ) (X : ℝ) (hN : 0 < N)
    (hX : 1 ≤ X) (hq : Monotone q) (hperiod : ∀ j, q (j+N) = q j + 1) :
    let o := fun j => (∑ k ∈ range N, exp (-X*q (j+k))) / (1-exp (-X))
    (∀ j, o j - o (j+1) = exp (-X*q j)) ∧
      ∀ (j : ℕ) (b f U : ℝ), 0 ≤ b → b ≤ U → 0 ≤ f → f ≤ U → 4*U ≤ exp (-X*q j) →
        -exp (-X*q j)/4 ≤ b-f ∧ 0 < o j + (b-f) ∧
          o j + (b-f) ≤ (2*(N : ℝ)+1) * exp (-X*q j) := by
  intro o
  have hden : 1/2 ≤ 1-exp (-X) := by
    have h := add_one_le_exp X
    rw [exp_neg, ← one_div]
    have hi : 1 / exp X ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hp : 0 < 1-exp (-X) := by linarith
  have diff (j : ℕ) : o j - o (j+1) = exp (-X*q j) := by
    dsimp only [o]
    rw [← sub_div, div_eq_iff hp.ne', ← sum_sub_distrib]
    have hs := sum_range_sub' (fun k => exp (-X*q (j+k))) N
    simp only [Nat.add_zero, hperiod] at hs
    have he : exp (-X*(q j+1)) = exp (-X*q j) * exp (-X) := by
      rw [mul_add, mul_one, exp_add]
    rw [he] at hs
    have hh (k : ℕ) : j + 1 + k = j + (k + 1) := by omega
    simp_rw [hh]
    linarith
  refine ⟨diff, ?_⟩
  intro j b f U hb hb' hf hf' hu
  have hl : 0 < o (j+1) :=
    div_pos (sum_pos (fun _ _ => exp_pos _) ⟨0, mem_range.mpr hN⟩) hp
  have hsum : (∑ k ∈ range N, exp (-X*q (j+k))) ≤ N * exp (-X*q j) := by
    calc
      _ ≤ ∑ _k ∈ range N, exp (-X*q j) := by
        refine sum_le_sum fun k _ => exp_le_exp.mpr ?_
        nlinarith [hq (show j ≤ j+k by omega)]
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  have ho : o j ≤ 2*N*exp (-X*q j) := by
    apply (div_le_iff₀ hp).mpr
    linarith [mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ 2*(N : ℝ)*exp (-X*q j))]
  exact ⟨by linarith, by linarith [diff j], by linarith⟩

private theorem swap_cost {d : Type} [Fintype d] [DecidableEq d]
    (p r : d → ℝ) (a i : d) (X c : ℝ) :
    affineCost univ X p r c - affineCost univ X p (fun k => r (Equiv.swap i a k)) c =
      (r a-r i) * (exp (-X*p a) - exp (-X*p i)) := by
  by_cases h : i = a
  · subst i
    simp
  let s := fun k => r (Equiv.swap i a k)
  have split (u : d → ℝ) : affineCost univ X p u c =
      c + (u i * exp (-X*p i) + (u a * exp (-X*p a) +
        ∑ k ∈ (univ.erase i).erase a, u k * exp (-X*p k))) := by
    unfold affineCost
    rw [← add_sum_erase _ _ (mem_univ i),
      ← add_sum_erase _ _ (mem_erase.mpr ⟨Ne.symm h, mem_univ a⟩)]
  have hrest : (∑ k ∈ (univ.erase i).erase a, s k * exp (-X*p k)) =
      ∑ k ∈ (univ.erase i).erase a, r k * exp (-X*p k) := by
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨hka, hki⟩ := mem_erase.mp hk
    dsimp only [s]
    rw [Equiv.swap_apply_of_ne_of_ne (mem_erase.mp hki).1 hka]
  rw [split r, split s, hrest]
  simp only [s, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

/-- **Lemma 7.1, adjoining one center.** A profile r has its smallest slope t
at i. Move t to a coordinate a of smallest input exponent by swapping i and a.
The swapped profile must also be available at the same price. If r is δ-optimal,
the swapped profile is δ-optimal on the remaining coordinates after deleting a
and cancelling the common shift f. The child lower bound t−σ holds everywhere.
Any error bound ε ≥ σ for that restricted profile gives error at most ε+σ for
the original profile, including ties. The hypotheses specify the center fit
and the required smallness of δ. -/
theorem adjoin_center {d : Type} [Fintype d] [DecidableEq d] (p r : d → ℝ) (a i : d)
    (family : (d → ℝ) → ℝ → Prop) (X σ δ t c f : ℝ)
    (hx : 0 ≤ X) (hmin : ∀ u, p a ≤ p u) (hrt : r i = t) (hr : ∀ u, t ≤ r u)
    (hclose : |p a - t| ≤ σ) (hsep : 2 ≤ exp (X*σ)) (hδ : δ ≤ σ * exp (-X*p i))
    (swap : family (fun k => r (Equiv.swap i a k)) (c-f))
    (near : ∀ s b, family s b → affineCost univ X p r (c-f) ≤ affineCost univ X p s b + δ) :
    let v := fun k => r (Equiv.swap i a k)
    (∀ k, t-σ ≤ p k) ∧
      (∀ s b, s a = t → family s (b-f) →
        affineCost (univ.erase a) X p v c ≤ affineCost (univ.erase a) X p s b + δ) ∧
      ∀ ε : ℝ, σ ≤ ε → (∀ k, k ≠ a → |p k - v k| ≤ ε) → ∀ k, |p k - r k| ≤ ε+σ := by
  intro v
  have hv : v a = t := by simp only [v, Equiv.swap_apply_right, hrt]
  have gain : affineCost univ X p r (c-f) - affineCost univ X p v (c-f) =
      (r a-t) * (exp (-X*p a) - exp (-X*p i)) := by
    rw [← hrt]
    exact swap_cost p r a i X (c-f)
  have hm : exp (-X*p i) ≤ exp (-X*p a) := exp_le_exp.mpr (by nlinarith [hmin i])
  have improve : affineCost univ X p v (c-f) ≤ affineCost univ X p r (c-f) :=
    sub_nonneg.mp (gain.symm ▸ mul_nonneg (sub_nonneg.mpr (hr a)) (sub_nonneg.mpr hm))
  have budget : (r a-t) * (exp (-X*p a) - exp (-X*p i)) ≤ δ := by
    rw [← gain]
    exact sub_le_iff_le_add'.mpr (near v _ swap)
  obtain ⟨hlo, hhi⟩ := abs_le.mp hclose
  refine ⟨fun k => by linarith [hmin k], ?_, ?_⟩
  · intro s b hs hb
    have h := improve.trans (near s _ hb)
    unfold affineCost at h ⊢
    rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ (fun k => s k * exp (-X*p k))
      (mem_univ a), hv, hs] at h
    linarith
  intro ε hε hchild k
  have hσ := (abs_nonneg _).trans hclose
  by_cases hia : i = a
  · subst i
    by_cases hk : k = a
    · subst k
      rw [hrt]
      exact hclose.trans (by linarith)
    · have h := hchild k hk
      simp only [v, Equiv.swap_self, Equiv.refl_apply] at h
      exact h.trans (by linarith)
  have hc := hchild i hia
  simp only [v, Equiv.swap_apply_left] at hc
  have hd : p i ≤ p a + σ ∨ r a - t ≤ σ := by
    rcases le_or_gt (p i) (p a + σ) with h | h
    · exact Or.inl h
    right
    have h2 : 2 * exp (-X*p i) ≤ exp (-X*p a) := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left hsep (exp_pos _).le).trans (scale_compare hx h.le)
    apply le_of_mul_le_mul_right _ (exp_pos (-X*p i))
    exact (mul_le_mul_of_nonneg_left (by linarith : exp (-X*p i) ≤ exp (-X*p a) - exp (-X*p i))
      (sub_nonneg.mpr (hr a))).trans (budget.trans hδ)
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp hc
  by_cases hki : k = i
  · subst k
    rw [hrt]
    rcases hd with h | h <;> exact abs_le.mpr ⟨by linarith [hmin i], by linarith⟩
  by_cases hka : k = a
  · subst k
    rcases hd with h | h <;> exact abs_le.mpr ⟨by linarith, by linarith [hr a]⟩
  have h := hchild k hka
  simp only [v, Equiv.swap_apply_of_ne_of_ne hki hka] at h
  exact h.trans (by linarith)


private theorem score_flip {d : Type} [Fintype d] [DecidableEq d] (l : d → ℕ)
    (u : d) (s L m Q c : ℝ) (R : d → ℝ) (hQ : 0 < Q) :
    let y := fun t => (l t : ℝ) + 2*L + (if t = u then s else 0)
    let Z := fun t => m - R t
    affineScore (2*L * (∑ t, Z t) - Q*c) Z l + s * Z u =
      (∑ t, y t * m) - Q * (c + ∑ t, R t * (y t / Q)) := by
  intro y Z
  have h : s * Z u = ∑ t, (if t = u then s else 0) * Z t := by simp [ite_mul]
  unfold affineScore
  rw [h, mul_add Q, mul_sum, mul_sum, add_comm (Q*c), sub_add_eq_sub_sub, ← sum_sub_distrib]
  have hy (t : d) : y t * m - Q * (R t * (y t / Q)) =
      2*L * Z t + (l t : ℝ) * Z t + (if t = u then s else 0) * Z t := by
    rw [mul_left_comm Q, mul_div_cancel₀ _ hQ.ne']
    dsimp only [y, Z]
    ring
  simp_rw [hy, sum_add_distrib]
  ring

/-- Section 7, passage from an infinite list of affine slopes to a finite set of
log prices. Keep all labels below the indicated cutoff coordinatewise. The global
minimum and the near-fit property are those of the affine selection lemma written
in positive Y coordinates. Unit-cube multiplicity is assumed only on retained labels. -/
theorem infinite_to_fitted {d P : Type} [Fintype d] [DecidableEq d]
    (S : Set (d → ℕ)) (R : P → d → ℝ) (c η : P → ℝ) (T : Finset P)
    (m X L Q ρ : ℝ) (M : ℕ) (hQ : 0 < Q) (hlog : log Q = X*m)
    (hX : 0 < X) (hL : 1 ≤ L) (hρ : 0 ≤ ρ) (hbudget : X ≤ ρ*L)
    (hη : ∀ z, η z ≤ 1) (hstock : ∀ l ∈ S, ∀ t, (l t : ℝ) + 3*L ≤ Q)
    (keep : ∀ z, (∀ t, R z t ≤ m+1) → z ∈ T)
    (cube : ∀ v : d → ℝ, (univ.filter (fun z : T => ∀ t,
      v t - 1 < R z t ∧ R z t ≤ v t)).card ≤ M)
    (full : ∀ Y : d → ℝ, (∀ t, 0 < Y t ∧ Y t ≤ 1) →
      let cost := fun z => c z + ∑ t, R z t * Y t
      ∃ k, (∀ z, cost k ≤ cost z) ∧ ∀ z δ, (∀ t, δ ≤ ρ * Y t) →
        cost z ≤ cost k + δ → ∀ t, |X * R z t + log (Y t)| ≤ η z * X) :
    let Z := fun (z : T) t => m - R z t
    fittedPrices S (fun z => affineScore (2*L * (∑ t, Z z t) - Q*c z) (Z z))
      Z (fun z => η z) M X L := by
  intro Z
  constructor
  · intro v
    apply le_trans _ (cube (fun t => m - (v t : ℝ)))
    refine card_le_card ?_
    intro z hz
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro t
    have he := (mem_filter.mp hz).2 t
    have h1 := Int.floor_le (Z z t)
    have h2 := Int.lt_floor_add_one (Z z t)
    rw [he] at h1 h2
    dsimp only [Z] at h1 h2 ⊢
    constructor <;> linarith
  intro l hl u s hs z hz
  let y := fun t => (l t : ℝ) + 2*L + (if t = u then s else 0)
  let Y := fun t => y t / Q
  have hy (t) : L ≤ y t ∧ y t ≤ Q := by
    obtain ⟨lo, hi⟩ := abs_le.mp hs
    dsimp only [y]
    split <;> constructor <;> linarith [hstock l hl t, Nat.cast_nonneg (α := ℝ) (l t)]
  have hpos (t) : 0 < y t := by linarith [(hy t).1]
  have hY (t) : 0 < Y t ∧ Y t ≤ 1 :=
    ⟨div_pos (hpos t) hQ, (div_le_one hQ).mpr (hy t).2⟩
  obtain ⟨k, _, hfit⟩ := full Y hY
  have hk := hfit k 0 (fun t => mul_nonneg hρ (hY t).1.le) (by simp)
  have hlogY (t) : log (Y t) = log (y t) - X*m := by
    rw [show Y t = y t / Q from rfl, log_div (hpos t).ne' hQ.ne', hlog]
  have hkeep : k ∈ T := by
    apply keep
    intro t
    have hb := (abs_le.mp (hk t)).2
    rw [hlogY] at hb
    have hg : 0 ≤ log (y t) := log_nonneg (hL.trans (hy t).1)
    apply le_of_mul_le_mul_left _ hX
    nlinarith [hη k]
  let v : T := ⟨k, hkeep⟩
  have hb := hz v
  have hf (q : T) : affineScore (2*L * (∑ t, Z q t) - Q*c q) (Z q) l + s * Z q u =
      (∑ t, y t * m) - Q * (c q + ∑ t, R q t * Y t) :=
    score_flip l u s L m Q (c q) (R q) hQ
  rw [hf v, hf z] at hb
  have hcost : c z + ∑ t, R z t * Y t ≤ c k + (∑ t, R k t * Y t) + X/Q := by
    apply le_of_mul_le_mul_left _ hQ
    rw [mul_add Q _ (X/Q), mul_div_cancel₀ _ hQ.ne']
    dsimp only [v] at hb
    linarith
  have ht (t) : X/Q ≤ ρ * Y t := by
    dsimp only [Y]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hbudget.trans (mul_le_mul_of_nonneg_left (hy t).1 hρ)) hQ.le
  have h := hfit z (X/Q) ht hcost u
  rw [hlogY] at h
  dsimp only [y] at h
  rw [ite_eq_left (rfl : u = u)] at h
  dsimp only [Z]
  rw [show log ((l u : ℝ) + 2*L+s) - X * (m - R z u) =
    X * R z u + (log ((l u : ℝ) + 2*L+s) - X*m) by ring]
  exact h

end SharpTailsProofs
