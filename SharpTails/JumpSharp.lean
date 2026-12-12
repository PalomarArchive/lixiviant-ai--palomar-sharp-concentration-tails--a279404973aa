module

public import SharpTails.JumpConclusion
public import SharpTails.PriceProof

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset Real MeasureTheory Pricing

/-- Theorem 2.1, stopped law. With weak reversibility, positive coefficient bounds
and 0 < ζ < 1, one radius threshold works for every V ≥ 1, H ≥ 0, initial count
at most C₀V and compensated stopped law. The nonempty label set permits padding. -/
theorem jump_sharp_crossing {I : Type} [Fintype I] [Nonempty I] [DecidableEq I] {d : ℕ}
    (y z : I → Fin d → ℕ) (lo hi : I → ℝ) (C₀ ζ : ℝ)
    (hw : jumpCycles y z) (hk : ∀ i, 0 < lo i ∧ lo i ≤ hi i)
    (hζ : 0 < ζ) (hζ' : ζ < 1) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ V R H : ℝ, 1 ≤ V → R₁ ≤ R → 0 ≤ H →
      ∀ (s : Fin d → ℕ), (countStock s : ℝ) ≤ C₀ * V →
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (n : Ω → ℕ) (X : Ω → ℕ → Fin d → ℕ) (L : Ω → ℕ → I) (T : Ω → ℕ → ℝ)
        (k : Ω → ℝ → I → ℝ), StoppedMassAction μ y z lo hi V R H s n X L T k →
        μ.real {ω | ∃ j ≤ n ω, V * R ≤ countStock (X ω j)} ≤
          min 1 ((1+H) * exp (-(1-ζ) * (V * R * log R))) := by
  let deg (i : I) := max (countStock (y i)) (countStock (z i))
  let F := univ.image deg
  have hf : F.Nonempty := univ_nonempty.image deg
  let q := max 1 (F.max' hf)
  have hq : 1 ≤ q := le_max_left _ _
  have hd (i : I) : deg i ≤ q :=
    (Finset.le_max' F (deg i) (mem_image_of_mem deg (mem_univ i))).trans (le_max_right _ _)
  have hy (i : I) : countStock (y i) ≤ q := (le_max_left _ _).trans (hd i)
  have hz (i : I) : countStock (z i) ≤ q := (le_max_right _ _).trans (hd i)
  let G := jumpGraph q y z hw
  have mass (e) : ∑ i, G.a e i = ∑ i, G.b e i := by
    have h := jumpGraphDegree y z hw hq hy hz e
    exact h.1.trans h.2.symm
  obtain ⟨ρ, hρ, hp⟩ := G.all_prices mass
  have he : 0 < min ρ (ζ / 4) := lt_min hρ (by positivity)
  exact jump_crossing_of_prices q y z lo hi C₀ ζ (1 - min ρ (ζ / 4)) hw hq hy hz hk hζ hζ'
    (sub_le_sub_left (min_le_right _ _) _) (sub_le_self _ he.le)
    (hp _ he (min_le_left _ _))

end SharpTailsProofs

end