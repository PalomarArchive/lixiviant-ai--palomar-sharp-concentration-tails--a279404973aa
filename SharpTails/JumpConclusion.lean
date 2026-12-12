module

public import SharpTails.JumpReindex

/-! The price inequality on a single lifted graph suffices for a
uniform bound on the hitting event of every stopped law. -/

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset Real MeasureTheory Pricing

theorem jump_crossing_of_prices {I : Type} [Fintype I] [DecidableEq I] {d : ℕ}
    (q : ℕ) (y z : I → Fin d → ℕ) (lo hi : I → ℝ) (C₀ ζ θ : ℝ)
    (hw : jumpCycles y z) (hq : 1 ≤ q)
    (hy : ∀ i, countStock (y i) ≤ q) (hz : ∀ i, countStock (z i) ≤ q)
    (hk : ∀ i, 0 < lo i ∧ lo i ≤ hi i)
    (hζ : 0 < ζ) (hζ' : ζ < 1) (hθ : 1 - ζ / 4 ≤ θ) (hθ' : θ ≤ 1)
    (prices : let G := jumpGraph q y z hw
              PriceLemma G.a G.b G.i G.j G.active θ) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ V R H : ℝ, 1 ≤ V → R₁ ≤ R → 0 ≤ H →
      ∀ (s : Fin d → ℕ), (countStock s : ℝ) ≤ C₀ * V →
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (n : Ω → ℕ) (X : Ω → ℕ → Fin d → ℕ) (L : Ω → ℕ → I) (T : Ω → ℕ → ℝ)
        (k : Ω → ℝ → I → ℝ), StoppedMassAction μ y z lo hi V R H s n X L T k →
        μ.real {ω | ∃ j ≤ n ω, V * R ≤ countStock (X ω j)} ≤
          min 1 ((1+H) * exp (-(1-ζ) * (V * R * log R))) := by
  let C := 1 + ∑ i, hi i
  let D := 1 + ∑ i, (lo i)⁻¹
  have hu (i : I) : 0 ≤ hi i := (hk i).1.le.trans (hk i).2
  have hl (i : I) : 0 ≤ (lo i)⁻¹ := inv_nonneg.mpr (hk i).1.le
  have hC : 1 ≤ C := le_add_of_nonneg_right (sum_nonneg (fun i _ => hu i))
  have hD : 1 ≤ D := le_add_of_nonneg_right (sum_nonneg (fun i _ => hl i))
  have hd : 0 < D := by linarith
  have ha : 0 < 1 / D := one_div_pos.mpr hd
  have ha' : 1 / D ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have box (i : I) : 1 / D ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ C := by
    refine ⟨(div_le_iff₀ hd).mpr ?_, (hk i).2, ?_⟩
    · have bound : (lo i)⁻¹ ≤ D := (single_le_sum (f := fun j => (lo j)⁻¹)
        (fun j _ => hl j) (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
      have h := mul_le_mul_of_nonneg_left bound (hk i).1.le
      rwa [mul_inv_cancel₀ (hk i).1.ne'] at h
    · exact (single_le_sum (f := hi) (fun j _ => hu j)
        (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨R₀, rows⟩ := jump_rows_from_test q y z lo hi (1/D) C θ hq hy hz ha ha' hC box
    (jumpGraphTest y z hw hq hy hz θ (by linarith) prices)
  exact uniform_jump_event q y z lo hi C C₀ ζ θ R₀ hq hy hz (by linarith)
    (fun i => ⟨(hk i).1.le, (box i).2⟩) hζ hζ' hθ hθ' rows

end SharpTailsProofs

end