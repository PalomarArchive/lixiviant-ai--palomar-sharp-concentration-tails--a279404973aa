module

public import SharpTails.FamilyInduction

/-!
# An infinite affine family

A fixed grid of nonnegative vectors with finitely many coordinate fractions
suffices. At a given log pressure, use the infimum of the realized offsets at
a slope. The spare half of the comparison slack pays for approximation to
that infimum, independently of the size of the smallest input. Unused grid
points receive a penalty strictly larger than the flat competitor's cost
throughout the fitting region.
-/

@[expose] public section

noncomputable section

namespace SharpTailsProofs.Families
open Finset Real

variable {d : Type} [Fintype d] [Nonempty d]

def Selection (B : Bounds) (E : (d → ℝ) → ℝ) (ρ X : ℝ) : Prop :=
  ∃ c : Grid d B → ℝ, (∀ z, 0 ≤ c z) ∧
    ∀ Y : d → ℝ, (∀ t, 0 < Y t) →
      let cost := fun z : Grid d B => c z + ∑ t, z.val t * Y t
      ∃ u, (∀ z, cost u ≤ cost z) ∧ ((∀ t, Y t ≤ 1) →
        ∀ z δ, (∀ t, δ ≤ ρ * Y t) → cost z ≤ cost u + δ →
          ∀ t, |X * z.val t + log (Y t)| ≤ E (typeOfSlope z.val) * X)

private theorem fixed_selection (B : Bounds) (E : (d → ℝ) → ℝ)
    (hb : Ready 0 E B) (X : ℝ) (hx : B.onset ≤ X) (hX : 0 < X) :
    Selection B E (min (1/2) (B.slack/2)) X := by
  classical
  obtain ⟨F, ⟨f,hf⟩, size, fit⟩ := hb 0 X hx
  simp only [Nat.cast_zero, zero_add] at hf size fit
  let u₀ : Grid d B := ⟨fun _ => 0, fun i => ((size _ _ hf).1 i)⟩
  let offsets (z : Grid d B) := {b | F z.val b}
  let c (z : Grid d B) := if (offsets z).Nonempty then sInf (offsets z) else B.cap + 1
  have hn (z : Grid d B) : 0 ∈ lowerBounds (offsets z) :=
    fun b h => (size _ _ h).2.1
  have hc (z : Grid d B) : 0 ≤ c z := by
    dsimp only [c]
    split
    · next h => exact le_csInf h (hn z)
    · linarith [B.cap_pos]
  have hle (z : Grid d B) (b : ℝ) (h : F z.val b) : c z ≤ b := by
    have he : (offsets z).Nonempty := ⟨b,h⟩
    dsimp only [c]
    rw [ite_eq_left he]
    exact csInf_le ⟨0,hn z⟩ h
  refine ⟨c,hc,?_⟩
  intro Y hy cost
  obtain ⟨u,hbest⟩ := minimize B Y hy c hc u₀
  refine ⟨u,hbest,?_⟩
  intro hsmall z δ hδ hz
  obtain ⟨m,_,hm⟩ := exists_min_image univ Y univ_nonempty
  have hδ₁ : δ ≤ 1/2 := (hδ m).trans (by
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hy m).le).trans
      (mul_le_of_le_one_right (by norm_num) (hsmall m)))
  have flat : cost u₀ ≤ B.cap := by
    have h := hle u₀ f hf
    have h' : f ≤ B.cap := (size _ _ hf).2.2.trans
      (mul_le_of_le_one_right B.cap_pos.le
        (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hX.le) B.decay_pos.le)))
    simpa [cost,u₀] using h.trans h'
  have present : (offsets z).Nonempty := by
    by_contra h
    have hh : B.cap + 1 ≤ cost z := by
      have hz' : c z = B.cap + 1 := ite_eq_right h
      dsimp only [cost]
      rw [hz']
      exact le_add_of_nonneg_right (sum_nonneg fun t _ =>
        mul_nonneg (z.property t).1 (hy _).le)
    have hbu : cost u ≤ cost u₀ := hbest _
    linarith
  let ε := B.slack/2 * Y m
  have he : 0 < ε := mul_pos (half_pos B.slack_pos) (hy m)
  obtain ⟨b,hb',happrox⟩ : ∃ b, F z.val b ∧ b < c z + ε := by
    by_contra! h
    have h' : c z + ε ≤ sInf (offsets z) := le_csInf present (fun x hx' => h x hx')
    have h'' : c z = sInf (offsets z) := ite_eq_left present
    linarith
  let p := fun t => -log (Y t)/X
  have hp (t) : 0 ≤ p t :=
    div_nonneg (neg_nonneg.mpr (log_nonpos (hy t).le (hsmall t))) hX.le
  have hprod (t) : -X * p t = log (Y t) := by
    dsimp only [p]
    rw [neg_mul, mul_div_cancel₀ _ hX.ne', neg_neg]
  have heq (t) : exp (-X*p t) = Y t := by rw [hprod,exp_log (hy _)]
  have hclose : Close E p z.val := by
    apply fit _ b hb' p (δ+ε)
    · intro t
      linarith [B.margin_pos, hp t]
    · intro t
      rw [heq]
      have hd := (hδ t).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (hy _).le)
      have hε := mul_le_mul_of_nonneg_left (hm t (mem_univ _)) (half_pos B.slack_pos).le
      dsimp only [ε]
      linarith
    · intro r b' hr
      let v : Grid d B := ⟨r,(size _ _ hr).1⟩
      have cmp : cost z ≤ cost v + δ := hz.trans (add_le_add (hbest v) le_rfl)
      have hv : c v ≤ b' := hle v b' hr
      unfold affineCost
      simp_rw [heq]
      dsimp only [cost, v] at cmp hv
      linarith
  intro t
  rw [← hprod t, show X * z.val t + -X * p t = (p t - z.val t) * (-X) by ring,
    abs_mul, abs_neg, abs_of_pos hX]
  exact mul_le_mul_of_nonneg_right (hclose t) hX.le

/- Lemma 7.1 for any positive tolerance on fractional vectors.
The asserted comparison budget is a fixed fraction of the smallest input. -/
theorem infinite_selection (E : (d → ℝ) → ℝ) (he : ∀ v, 0 < E v) :
    ∃ (B : Bounds) (M : ℕ) (α ρ X₀ : ℝ), 0 < α ∧ 0 < ρ ∧
      (∀ z : Grid d B, α ≤ E (typeOfSlope z.val)) ∧
      (∀ v : d → ℝ, ∃ U : Finset (Grid d B), U.card ≤ M ∧
        ∀ z : Grid d B, (∀ i, v i - 1 < z.val i ∧ z.val i ≤ v i) → z ∈ U) ∧
      ∀ X ≥ X₀, Selection B E ρ X := by
  obtain ⟨B,hB⟩ := constructFamily _ rfl 0 E he
  obtain ⟨α,hα,ht⟩ := gridTolerance E he B.grid
  obtain ⟨M, hM⟩ := grid_box (d := d) B
  refine ⟨B,M,α,min (1/2) (B.slack/2),max B.onset 1,hα,
    lt_min (by norm_num) (half_pos B.slack_pos),fun z => ht z.val (fun i => (z.property i).2),
    hM, ?_⟩
  intro X hX
  obtain ⟨h1,h2⟩ := max_le_iff.mp hX
  exact fixed_selection B E hB X h1 (by linarith)

end SharpTailsProofs.Families

