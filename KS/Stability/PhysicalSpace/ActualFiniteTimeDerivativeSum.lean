import KS.Stability.FiniteIntervals.AncestorUniformTimeModulus
import Mathlib.Analysis.Calculus.FDeriv.Measurable

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators

namespace KS.Stability

/-- All observed ancestor weights have genuine time derivatives on
one product-full set. Their finite-sum derivative is legitimate even
when individual foot identities are applied in different frames. -/
theorem PhysicalFiniteHeightLayer.observe_time_differentiable_ae
    {φ : H1} {hφ} (j : PhysicalFiniteHeightLayer φ hφ) (p s₀ : ℝ) :
    ∀ᵐ z ∂((volume : Measure ℝ).prod volume),
      DifferentiableAt ℝ (j.observe p s₀ z.2) z.1 := by
  have hC : Continuous (Function.uncurry (j.observe p s₀)) :=
    ((j.observe_joint_continuous p s₀).comp continuous_swap).congr (by rintro ⟨x,t⟩; rfl)
  have he : MeasurableSet {z : ℝ × ℝ | DifferentiableAt ℝ (j.observe p s₀ z.1) z.2} :=
    measurableSet_of_differentiableAt_with_param ℝ hC
  obtain ⟨K,hK⟩ := j.observe_uniform_time_lipschitz p s₀
  have hA : ∀ᵐ z ∂((volume : Measure ℝ).prod volume),
      DifferentiableAt ℝ (j.observe p s₀ z.1) z.2 :=
    (Measure.ae_prod_iff_ae_ae he).2
      (Eventually.of_forall fun x => (hK x).ae_differentiableAt_real)
  exact (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae hA

theorem physicalFiniteObservedLayers_total_time_deriv_ae
    {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (p s₀ : ℝ) :
    ∀ᵐ z ∂((volume : Measure ℝ).prod volume),
      HasDerivAt (fun t => ∑ i,(j i).observe p s₀ z.2 t)
        (∑ i,deriv ((j i).observe p s₀ z.2) z.1) z.1 := by
  have H := ae_all_iff.mpr (fun i => (j i).observe_time_differentiable_ae p s₀)
  filter_upwards [H] with z hz
  exact HasDerivAt.fun_sum (fun i _ => (hz i).hasDerivAt)


end KS.Stability
