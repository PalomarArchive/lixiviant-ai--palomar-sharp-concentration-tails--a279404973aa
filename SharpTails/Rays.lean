module

public import SharpTails.Cone
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace SharpTailsProofs

open Finset Filter Topology Module

/- On any finite set, a rational-linear endomorphism with rational image
can approximate the identity as closely as desired while fixing 1. -/
theorem rational_retraction {ι : Type} [Finite ι] (x : ι → ℝ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ f : ℝ →ₗ[ℚ] ℝ, f 1 = 1 ∧ (∀ t, ∃ q : ℚ, f t = q) ∧
      ∀ i, |f (x i) - x i| < ε := by
  classical
  let J := ↥(Basis.ofVectorSpaceIndex ℚ ℝ)
  let b : Basis J ℚ ℝ := Basis.ofVectorSpace ℚ ℝ
  let c := fun y : J → ℝ => b.constr ℚ y
  have ident : c b = LinearMap.id := b.constr_self ℚ (LinearMap.id : ℝ →ₗ[ℚ] ℝ)
  have cont (t : ℝ) : Continuous (fun y => c y t) := by
    simp only [c,Basis.constr_apply,Finsupp.sum,Rat.smul_def]
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
  have near : ∀ᶠ y in 𝓝 (⇑b), c y 1 ≠ 0 ∧ ∀ i, |c y (x i)/c y 1 - x i| < ε := by
    have hone : c b 1 ≠ 0 := by simp [ident]
    refine ((cont 1).continuousAt.eventually_ne hone).and (Filter.eventually_all.mpr ?_)
    intro i
    apply (ContinuousAt.abs (((cont (x i)).continuousAt.div (cont 1).continuousAt hone).sub
      continuousAt_const)).eventually (gt_mem_nhds ?_)
    simpa [ident] using he
  have dense : DenseRange (fun y : J → ℚ => fun i => (y i : ℝ)) :=
    DenseRange.piMap (f := fun _ : J => (Rat.cast : ℚ → ℝ)) (fun _ => Rat.denseRange_cast)
  obtain ⟨y,h⟩ := dense.mem_nhds near
  let z := fun i => (y i : ℝ)
  have cast (t : ℝ) : c z t = (b.constr ℚ y t : ℚ) := by
    simp [c,Basis.constr_apply,Finsupp.sum,z,Rat.smul_def]
  change c z 1 ≠ 0 ∧ ∀ i, |c z (x i)/c z 1-x i| < ε at h
  refine ⟨(c z 1)⁻¹ • c z,by simp [h.1],?_,?_⟩
  · intro t
    refine ⟨b.constr ℚ y t / b.constr ℚ y 1,?_⟩
    simp [cast,div_eq_mul_inv,mul_comm]
  intro i
  simpa [div_eq_mul_inv,mul_comm] using h.2 i

end SharpTailsProofs
