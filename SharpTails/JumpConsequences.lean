module

public import SharpTails.JumpConsequencesAsymptotic
public import SharpTails.JumpSharp

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Real MeasureTheory

/-- Theorem 2.1, localized law with weak reversibility, a positive rate
box, initial count at most C₀V and 0 < ζ < 1. The crossing bound holds for all
large radii and all deadlines. Almost surely each bounded interval has finitely many jumps. Given a,b > 0, a single radius bounds
the hit probability through exp(aV) by exp(−bV) at every V ≥ 1. -/
theorem jump_consequences {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {d : ℕ}
    (y z : I → Fin d → ℕ) (lo hi : I → ℝ) (C₀ ζ : ℝ)
    (hw : jumpCycles y z) (hk : ∀ i, 0 < lo i ∧ lo i ≤ hi i)
    (hζ : 0 < ζ) (hζ' : ζ < 1) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧
      (∀ V : ℝ, 1 ≤ V → ∀ (s : Fin d → ℕ), (countStock s : ℝ) ≤ C₀ * V →
        ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (X : Ω → ℕ → Fin d → ℕ) (L : Ω → ℕ → I) (U : Ω → ℕ → WithTop ℝ)
          (k : Ω → ℝ → I → ℝ), JumpLaw μ y z lo hi V s X L U k →
          (∀ R H : ℝ, R₁ ≤ R → 0 ≤ H → μ.real (jumpHit V R H X U) ≤
            min 1 ((1+H) * exp (-(1-ζ) * (V*R*log R)))) ∧
          (∀ᵐ ω ∂μ, jumpNonexplosive (U ω))) ∧
      ∀ a b : ℝ, 0 < a → 0 < b → ∃ R : ℝ, R₁ ≤ R ∧
        ∀ V : ℝ, 1 ≤ V → ∀ (s : Fin d → ℕ), (countStock s : ℝ) ≤ C₀ * V →
        ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (X : Ω → ℕ → Fin d → ℕ) (L : Ω → ℕ → I) (U : Ω → ℕ → WithTop ℝ)
          (k : Ω → ℝ → I → ℝ), JumpLaw μ y z lo hi V s X L U k →
          μ.real (jumpHit V R (exp (a*V)) X U) ≤ exp (-b*V) := by
  obtain ⟨R₁,hr,est⟩ := jump_sharp_crossing y z lo hi C₀ ζ hw hk hζ hζ'
  change JumpEstimate y z lo hi C₀ ζ R₁ at est
  refine ⟨R₁,hr,?_,?_⟩
  · intro V hV s hs Ω _ μ _ X L U k law
    exact ⟨fun _ _ hR hH => law.hit est hr hV hR hH hs,
      law.nonexplosion est hr hζ' hV hs⟩
  intro a b ha hb
  obtain ⟨R,hR,cost⟩ := jump_radius R₁ ζ a b hζ' ha hb
  refine ⟨R,hR,?_⟩
  intro V hV s hs Ω _ μ _ X L U k law
  exact (law.hit est hr hV hR (exp_pos _).le hs).trans ((min_le_right _ _).trans (cost V hV))

end SharpTailsProofs

end
