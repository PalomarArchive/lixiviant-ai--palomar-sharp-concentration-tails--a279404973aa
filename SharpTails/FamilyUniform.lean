module

public import SharpTails.FamilySelection
public import SharpTails.Uniform

/-!
# From the price lemma to a common factorial test

All constants and thresholds below are independent of the conserved
population. B is in logarithmic units, including the factor X.
-/

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset Real Families

def PriceLemma {d E : Type} [Fintype d] [Fintype E] (a b : E → d → ℕ)
    (i j : E → ℕ) (active : Set (d → ℕ)) (θ : ℝ) : Prop :=
  ∃ (K : ℝ) (B : ℝ → (d → ℝ) → (d → ℕ) → ℝ), 0 ≤ K ∧
    (∀ X ≥ 1, ∀ l ∈ active, ∀ z u : d → ℝ, (∀ t, 0 ≤ z t) → (∀ t, 0 ≤ u t) →
      ∀ D : ℝ, (∀ t, |z t-u t| ≤ D) → B X z l - B X u l ≤ K*X*D) ∧
    ∀ v : d → ℝ, ∃ η x₀ : ℝ, 0 < η ∧ ∀ X ≥ x₀, ∀ z : d → ℝ, (∀ t, 0 ≤ z t) →
      (∀ t, Int.fract (z t) = v t) → ∃ g : (d → ℕ) → ℝ, ∀ l ∈ active, 0 < g l ∧
        (∀ e ∈ univ.filter (fun e => a e ≤ l),
          |reducedDrift a b i j X (θ*X) z g l e| ≤ exp (B X z l + K*X)) ∧
        ∀ c : E → ℝ, (∀ e ∈ univ.filter (fun e => a e ≤ l),
          exp (-η*X) ≤ c e ∧ c e ≤ exp (η*X)) →
          ∑ e ∈ univ.filter (fun e => a e ≤ l), c e * reducedDrift a b i j X (θ*X) z g l e
            ≤ -exp (B X z l - K*X)

private theorem shifted_type (m : ℕ) (x : ℝ) :
    Int.fract (((m : ℝ)-x)+1) = Int.fract (-Int.fract x) := by
  have h : ((m : ℝ)-x)+1 = -Int.fract x + (((m : ℤ)-⌊x⌋+1 : ℤ) : ℝ) := by
    push_cast
    linarith [Int.fract_add_floor x]
  rw [h, Int.fract_add_intCast]

theorem uniform_of_price_lemma {d E : Type} [Fintype d] [Nonempty d] [Fintype E]
    (a b : E → d → ℕ) (i j : E → ℕ) (active : Set (d → ℕ)) (r θ : ℝ) (p : ℕ)
    (hr : 0 ≤ r) (ht : 0 < θ) (degree : ∀ e, (∑ t, a e t) = p ∧ (∑ t, b e t) = p)
    (prices : PriceLemma a b i j active θ) :
    ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ k : ℕ, ∃ h : (d → ℕ) → ℝ, ∀ l ∈ active, (∑ t, l t) ≤ k →
      0 < h l ∧ ∀ κ : E → ℝ, (∀ e ∈ univ.filter (fun e => a e ≤ l),
        exp (-r) ≤ κ e ∧ κ e ≤ exp r) →
        factorialRow (fun u => univ.filter (fun e => a e ≤ u)) a b i j X (θ*X) κ l h ≤ 0 := by
  classical
  obtain ⟨K,B,hK,hlip,tests⟩ := prices
  obtain ⟨η,hη⟩ := Classical.axiomOfChoice tests
  obtain ⟨x₀,hx₀⟩ := Classical.axiomOfChoice hη
  let rev := fun v : d → ℝ => fun t => Int.fract (-v t)
  let A : ℝ := 2*(2*p+1 : ℝ)
  have hA : 0 < A := by dsimp only [A]; positivity
  let ε := fun v => min (1/8 : ℝ) (η (rev v)/A)
  have he v : 0 < ε v := lt_min (by norm_num) (div_pos (hx₀ _).1 hA)
  obtain ⟨G,M,α,ρ,Y,hα,hρ,hgrid,hbox,select⟩ := infinite_selection ε he
  obtain ⟨W,hW⟩ := upperBound (fun f : d → G.grid => x₀ (rev (fun t => f t)))
  let limit := max 1 (max W Y)
  let tol := fun v : Grid d G => ε (typeOfSlope v.val)
  apply uniform_factorial_test (fun u => univ.filter (fun e => a e ≤ u)) a b i j
    active (fun v : Grid d G => v.val) tol M p limit θ K r α ρ ht hK hr hα hρ
    (fun v => ⟨hgrid v,(min_le_left _ _).trans (by norm_num)⟩)
    (fun l _ e he' => ⟨(mem_filter.mp he').2,degree e⟩)
    (fun v t => (v.property t).1) hbox
  · intro X hX
    obtain ⟨c,_,opt⟩ := select X (le_trans (le_max_of_le_right (le_max_right _ _)) hX)
    refine ⟨c,?_⟩
    intro y hy
    obtain ⟨v,hm,hfit⟩ := opt y (fun t => (hy t).1)
    exact ⟨v,hm,hfit (fun t => (hy t).2)⟩
  intro X hX m Z
  obtain ⟨hx,hmax⟩ := max_le_iff.mp hX
  refine ⟨fun v => B X (Z v), fun l hl z u => hlip X hx l hl (Z z) (Z u), ?_⟩
  intro z hz
  let v := rev (typeOfSlope z.val)
  have hth : x₀ v ≤ X := (hW (fun t => ⟨_, (z.property t).2⟩)).trans (max_le_iff.mp hmax).1
  obtain ⟨g,hg⟩ := (hx₀ v).2 X hth (Z z) hz (fun t => shifted_type m (z.val t))
  refine ⟨g,?_⟩
  intro l hl
  obtain ⟨hg₁,hg₂,hrow⟩ := hg l hl
  refine ⟨hg₁,hg₂,?_⟩
  intro c hc
  have hm : tol z ≤ η v / A := min_le_right _ _
  have hsmall : (2*p+1 : ℝ)*(2*(tol z*X)) ≤ η v*X := by
    have hb := mul_le_mul_of_nonneg_right ((le_div_iff₀ hA).mp hm)
      (by linarith : 0 ≤ X)
    dsimp only [A] at hb
    linarith
  apply hrow c
  intro e he'
  obtain ⟨lo,hi⟩ := hc e he'
  exact ⟨(exp_le_exp.mpr (by linarith)).trans lo, hi.trans (exp_le_exp.mpr hsmall)⟩

end SharpTailsProofs

