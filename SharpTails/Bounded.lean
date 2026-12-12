module

public import SharpTails.Costs
public import SharpTails.Prepare

/-!
# The bounded-price base of the induction

For fixed scores a finite family of matched returns gives a single gap.
It applies to two distinct comparisons because a strict drop of nonnegative
order must occur at order zero, making its comparison score the first
score of a return. Use the rank construction afresh at each pressure.
-/

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset Real

private abbrev BS (d : ℕ) := Fin d → ℕ
private abbrev BR (d : ℕ) := BS d → BS d → ℝ → ℝ → ℝ → Prop

private theorem target_score {d : ℕ} {R : BR d}
    {V : Set ℝ} (scores : ∀ x y v h o, R x y v h o → v ∈ V)
    {x y : BS d × ℝ × ℕ} (path : Relation.ReflTransGen (matchedLink R) x y)
    (hy : y.2.1 ∈ V) : x.2.1 ∈ V := by
  induction path with
  | refl => exact hy
  | tail _ e ih =>
    obtain ⟨o,he,_⟩ := e
    exact ih (scores _ _ _ _ o he)

private theorem choice_discount (ε γ H : ℝ) (N : ℕ)
    (he : 0 < ε) (he' : ε < 1) (hg : 0 < γ) (hg' : γ ≤ 1) :
    ∃ η X₀ : ℝ, 0 < η ∧ η ≤ 1 ∧ 1 ≤ X₀ ∧ ∀ X ≥ X₀,
      3 ≤ (1-ε)*X*γ ∧ (4*η*X) * ((N : ℝ)+1) ≤ (X-(1-ε)*X)*γ ∧
      H ≤ exp (4*η*X/2) := by
  let β := ε*γ / ((N : ℝ)+1)
  have hb : 0 < β := by dsimp [β]; positivity
  have hbe : β * ((N : ℝ)+1) = ε*γ := div_mul_cancel₀ _ (by positivity)
  have h1 : β ≤ 1 := by
    have h := mul_le_of_le_one_right he.le hg'
    linarith only [h, hbe, he', mul_nonneg hb.le (Nat.cast_nonneg N)]
  have hθ : 0 < 1-ε := by linarith
  refine ⟨β/4, max 1 (max (3 / ((1-ε)*γ)) (2*H / β)), by positivity,
    by linarith only [h1], le_max_left _ _, ?_⟩
  intro X hX
  obtain ⟨hX1,hX2⟩ := max_le_iff.mp (max_le_iff.mp hX).2
  refine ⟨by linarith only [(div_le_iff₀ (by positivity : 0 < (1-ε)*γ)).mp hX1], ?_, ?_⟩
  · linarith only [congrArg (fun t : ℝ => t*X) hbe]
  · linarith only [(div_le_iff₀ hb).mp hX2, add_one_le_exp (4*(β/4)*X/2)]

private theorem label_cases (u v q r γ t B : ℝ)
    (h1 : min u (r-(v-u)) ≤ q) (h2 : min v (q+(v-u)) ≤ r)
    (hsrc : u < q → γ ≤ q-u) (hdst : v < r → γ ≤ r-v)
    (cost : q ≤ u → q+(v-u) = r → |t| ≤ B) :
    (u-q ≤ -γ ∧ u-q ≤ r-q-(v-u)) ∨ (u-q = 0 ∧ γ ≤ r-q-(v-u)) ∨
      (0 ≤ u-q ∧ r-q-(v-u) = 0 ∧ |t| ≤ B) := by
  rcases lt_or_ge u q with h|h
  · left
    rw [min_eq_left (by linarith only [h] : v ≤ q+(v-u))] at h2
    exact ⟨by linarith only [hsrc h], by linarith only [h2]⟩
  rw [min_eq_right (by linarith only [h] : q+(v-u) ≤ v)] at h2
  right
  rcases h2.eq_or_lt with hh|hh
  · exact Or.inr ⟨sub_nonneg.mpr h, by linarith only [hh], cost h hh⟩
  have he : q = u := by
    rcases min_le_iff.mp h1 with h'|h' <;> linarith only [h',h,hh]
  exact Or.inl ⟨by linarith only [he], by linarith only [he,hdst (by linarith only [he,hh])]⟩

private theorem range_count {S : Type} (V : Finset ℝ) (Q : S → ℝ) (j : S → ℕ)
    (N : ℕ) (G : ℝ → ℕ → ℝ) (hq : ∀ x, Q x ∈ V) (hj : ∀ x, j x ≤ N) :
    ∃ T : Finset ℝ, T.card ≤ V.card * (N+1) ∧ ∀ x, G (Q x) (j x) ∈ T := by
  classical
  refine ⟨(V ×ˢ range (N+1)).image (fun p => G p.1 p.2), card_image_le.trans ?_, ?_⟩
  · rw [card_product, card_range]
  · intro x
    exact mem_image.mpr ⟨(Q x, j x), mem_product.mpr
      ⟨hq x, mem_range.mpr (Nat.lt_succ_of_le (hj x))⟩, rfl⟩

private theorem small_slack (U : Set ℝ) (hf : U.Finite) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ u ∈ U, ρ * |u| ≤ 1 := by
  obtain ⟨M,hM⟩ := (hf.image (fun t => |t|)).bddAbove
  have hp : (0 : ℝ) < max 1 M := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨1 / max 1 M, by positivity, div_le_self zero_le_one (le_max_left _ _), ?_⟩
  intro u hu
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hp, one_mul]
  exact (hM (Set.mem_image_of_mem _ hu)).trans (le_max_right _ _)

/-- Section 6.1, bounded-price base. The labels enumerate the allowed steps on
active stocks at one fixed price. A label's score changes from u to v. The
negative-loop condition and bounded matched returns are graph hypotheses.
A positive slack ρ obeying the height restriction exists. Every admissible
slack ε has a positive coefficient tolerance η and a common log pressure
threshold. The finite range bound K is independent of pressure and slack. -/
theorem bounded_price {d : ℕ} {E : Type}
    (R : (Fin d → ℕ) → (Fin d → ℕ) → ℝ → ℝ → ℝ → Prop)
    (V : Set ℝ) (hV : V.Finite)
    (scores : ∀ x y v h o, R x y v h o → v ∈ V)
    (lift : ∀ x y v h o, R x y v h o → ∀ r, R (x+r) (y+r) v h o)
    (back : ∀ x y v h o, R x y v h o →
      Relation.ReflTransGen (budgetStep R) (y,v+h,o) (x,v,0))
    (strict : ∀ x y, Relation.ReflTransGen (budgetStep R) x y →
      y.1 = x.1 → y.2.2 < x.2.2 → y.2.1 < x.2.1)
    (C : ℕ) (hc : 1 ≤ C)
    (ret : ∀ a z v h o, R a z v h o → ∃ n ≤ C,
      Relation.ReflTransGen (matchedLink R) (z,v+h,0) (a,v,n))
    (I : ↥(activeStocks R) → Finset E) (l r : E → ↥(activeStocks R)) (u v : E → ℝ)
    (L : ℕ) (hL : ∀ x, (I x).card ≤ L) (hl : ∀ x e, e ∈ I x → l e = x)
    (edge : ∀ e, ∃ o, R (l e).val (r e).val (u e) (v e-u e) o)
    (full : ∀ (x : ↥(activeStocks R)) z a h o, R x.val z a h o →
      ∃ e ∈ I x, (r e).val = z ∧ u e = a ∧ v e = a+h) :
    ∃ (K : ℕ) (ρ : ℝ), 0 < ρ ∧ ρ ≤ 1 ∧ (∀ x ∈ activeStocks R, ρ * |bestBudget R x| ≤ 1) ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 → (∀ x ∈ activeStocks R, ε * |bestBudget R x| ≤ 1) →
      ∃ η X₀ : ℝ, 0 < η ∧ η ≤ 1 ∧ 1 ≤ X₀ ∧ ∀ X ≥ X₀,
      ∃ (g : ↥(activeStocks R) → ℝ) (T : Finset ℝ), T.card ≤ K ∧ (∀ x, g x ∈ T) ∧
      (∀ x, 0 < g x) ∧
      let D := fun e =>
        exp ((X-(1-ε)*X)*u e+(1-ε)*X*v e) * g (r e) - exp (X*u e) * g (l e)
      (∀ e, |D e| ≤ exp (3*X)) ∧
      ∀ x (c : E → ℝ), (∀ e ∈ I x, exp (-η*X) ≤ c e ∧ c e ≤ exp (η*X)) →
        (∑ e ∈ I x, c e * D e) ≤ -exp (-3*X) := by
  classical
  obtain ⟨_,fin,_,mono,_⟩ := active_records R V hV scores lift back
  obtain ⟨ρ,hρ,hρ',hr⟩ := small_slack _ fin
  obtain ⟨γ₀,hγ₀,sep⟩ := gap_above mono hV
  let γ := min 1 γ₀
  have hg : 0 < γ := lt_min zero_lt_one hγ₀
  have hg' : γ ≤ 1 := min_le_left _ _
  have gap (s) (hs : s ∈ V) (x) (hx : x ∈ activeStocks R) (hlt : s < bestBudget R x) :
      γ ≤ bestBudget R x - s := (min_le_right _ _).trans (sep _ hs _ hx hlt)
  obtain ⟨cap,hcap⟩ := hV.bddAbove
  have upper : ∀ x y a h o, R x y a h o → a ≤ cap := fun _ _ _ _ _ e => hcap (scores _ _ _ _ _ e)
  have dst (x y a h o) (e : R x y a h o) : a+h ∈ V := by
    obtain ⟨_,_,p⟩ := ret x y a h o e
    exact target_score scores p (scores _ _ _ _ _ e)
  obtain ⟨N,M,hM,fam⟩ := ranked_preparation R V hV scores lift back strict C hc ret
  let A := 4 * (1+M)
  let B := max (2*A) (C : ℝ)
  let Q := fun x : ↥(activeStocks R) => bestBudget R x.val
  let U := fin.toFinset
  have hU : ∀ x, Q x ∈ U := fun x => fin.mem_toFinset.mpr (Set.mem_image_of_mem _ x.property)
  have hA : 4 ≤ A := by dsimp [A]; linarith only [hM]
  have hB : 2*A ≤ B := le_max_left _ _
  have hC : (C : ℝ) ≤ B := le_max_right _ _
  have hB' : 0 ≤ B := by linarith only [hA, hB]
  refine ⟨U.card * (N+1), ρ, hρ, hρ', fun x hx => hr _ (Set.mem_image_of_mem _ hx), ?_⟩
  intro ε he he' hbound
  obtain ⟨η,X₀,hη,hη',hX₀,ok⟩ :=
    choice_discount ε γ (2 * ((L : ℝ)+1) * B) N he he' hg hg'
  refine ⟨η,X₀,hη,hη',hX₀,?_⟩
  intro X hX
  obtain ⟨hsep,hN,hsize⟩ := ok X hX
  have hx : 0 < X := zero_lt_one.trans_le (hX₀.trans hX)
  obtain ⟨τ,j,mt,t0,tN,hj,cost,wit⟩ := fam X hx.le
  let J := fun x : ↥(activeStocks R) => j x.val
  have hJ : ∀ x, J x ≤ N := fun x => hj _ x.property
  let w := (1-ε)*X
  let σ := 4*η*X
  have hw : 0 ≤ w := mul_nonneg (sub_nonneg.mpr he'.le) hx.le
  have hw' : w ≤ X := mul_le_of_le_one_left hx.le (by linarith only [he])
  have hs : 0 < σ := by dsimp [σ]; positivity
  have size (x) : 2 * (((I x).card : ℝ)+1) * B ≤ exp (σ/2) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hB') hsize
    linarith only [(Nat.cast_le.mpr (hL x) : ((I x).card : ℝ) ≤ L)]
  have hQ (x) : |(X-w)*Q x| ≤ X := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hw')]
    change (X-(1-ε)*X) * |bestBudget R x.val| ≤ X
    linarith only [mul_le_mul_of_nonneg_right (hbound _ x.property) hx.le]
  let o := fun e => u e - Q (l e)
  let G := fun e => Q (r e) - Q (l e) - (v e-u e)
  have cases' (e) : (o e ≤ -γ ∧ o e ≤ G e) ∨ (o e = 0 ∧ γ ≤ G e) ∨
      (0 ≤ o e ∧ G e = 0 ∧ |τ (J (r e)) - τ (J (l e))| ≤ B * exp (-X*o e)) := by
    obtain ⟨p,hp⟩ := edge e
    have left := scores _ _ _ _ _ hp
    have right := dst _ _ _ _ _ hp
    rw [add_sub_cancel] at right
    obtain ⟨_,hu,hv⟩ := budget_transmission upper hp (back _ _ _ _ _ hp) (l e).property
    rw [add_sub_cancel] at hv
    refine label_cases (u e) (v e) (Q (l e)) (Q (r e)) γ _ _ hu hv
      (gap _ left _ (l e).property) (gap _ right _ (r e).property) ?_
    intro h hh
    exact (cost _ _ _ _ _ hp (l e).property h hh).trans
      (mul_le_mul_of_nonneg_right hC (exp_pos _).le)
  have good (x) : ∃ e ∈ I x, (o e = 0 ∧ γ ≤ G e) ∨
      (0 ≤ o e ∧ G e = 0 ∧ τ (J (r e)) + exp (-X*o e) ≤ τ (J x)) := by
    obtain ⟨z,a,h,p,hp,le,alt⟩ := wit _ x.property
    obtain ⟨e,hi,hz,hu,hv⟩ := full x z a h p hp
    have hq : z ∈ activeStocks R := hz ▸ (r e).property
    refine ⟨e,hi,?_⟩
    dsimp [o,G,Q,J]
    rw [hl x e hi,hz,hu,hv]
    rcases alt with ⟨heq,hlow⟩ | ⟨heq,hcost⟩
    · left
      rw [heq] at hlow ⊢
      exact ⟨sub_self _, by linarith only [gap _ (dst _ _ _ _ _ hp) z hq hlow]⟩
    · right
      exact ⟨sub_nonneg.mpr le, by linarith only [heq], hcost⟩
  have main := prepare_discounted I l r u v o G Q J τ N X w σ γ A B hw hw' hs hg hg'
    hsep hN hA hB size hQ hJ mt (by dsimp [A]; linarith only [t0,tN]) hl
    (fun _ => rfl) (fun _ => rfl) cases' good
  let g₀ := fun (a : ℝ) (k : ℕ) => exp (-w*a) *
    ((A + ∑ i ∈ range k, exp (-σ * (↑(i+1 : ℕ) : ℝ)) * (τ (i+1) - τ i)) / A)
  obtain ⟨T,hT,cover⟩ := range_count U Q J N g₀ hU hJ
  refine ⟨fun x => g₀ (Q x) (J x), T, hT, cover, main.1, main.2.1, ?_⟩
  intro x c hcoef
  apply main.2.2 x c
  intro e he₁
  rw [show -σ/4 = -η*X by dsimp [σ]; ring, show σ/4 = η*X by dsimp [σ]; ring]
  exact hcoef e he₁

end SharpTailsProofs
