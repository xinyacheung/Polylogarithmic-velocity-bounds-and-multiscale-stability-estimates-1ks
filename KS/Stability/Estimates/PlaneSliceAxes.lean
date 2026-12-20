import KS.Stability.Estimates.FourSlotApproximationData
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.BoundedVariation
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
private theorem yline (z : TestPlane) (t : ℝ) : z+t • ((0,1) : TestPlane)=(z.1,z.2+t) := by
  ext <;> simp
private theorem tline (z : TestPlane) (t : ℝ) : z+t • ((1,0) : TestPlane)=(z.1+t,z.2) := by
  ext <;> simp
noncomputable def planeY (q : TestPlane → ℝ) (z : TestPlane) := deriv (fun y => q (z.1,y)) z.2
noncomputable def planeT (q : TestPlane → ℝ) (z : TestPlane) := deriv (fun t => q (t,z.2)) z.1
theorem plane_y_axis (q : TestPlane → ℝ) (hq : Continuous q) (K : ℝ≥0)
    (h : ∀ t,LipschitzWith K (fun y => q (t,y))) :
    Nonempty (PlaneTestAxis q (planeY q) (0,1)) ∧ Measurable (planeY q) ∧ ∀ z,|planeY q z|≤K := by
  have hc : Continuous (Function.uncurry (fun t y : ℝ => q (t,y))) := hq
  have he : MeasurableSet {z : TestPlane | DifferentiableAt ℝ (fun y => q (z.1,y)) z.2} :=
    measurableSet_of_differentiableAt_with_param ℝ hc
  have H := (Measure.ae_prod_iff_ae_ae (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) he).2 (Eventually.of_forall fun t => (h t).ae_differentiableAt_real)
  refine ⟨⟨⟨K,?_,?_⟩⟩,measurable_deriv_with_param (f := fun t y => q (t,y)) hc,fun z => norm_deriv_le_of_lipschitz (h z.1)⟩
  · intro z
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro a b
    simpa only [yline,dist_add_left] using (h z.1).dist_le_mul (z.2+a) (z.2+b)
  · filter_upwards [H] with z hz
    change DifferentiableAt ℝ (fun y => q (z.1,y)) z.2 at hz
    have H' := hz.hasDerivAt.comp_of_eq (0:ℝ) ((hasDerivAt_id (0:ℝ)).const_add z.2) (by simp)
    simpa only [yline,Function.comp_def,id_eq,add_zero,mul_one,planeY] using H'
theorem plane_t_axis (q : TestPlane → ℝ) (hq : Continuous q) (K : ℝ≥0)
    (h : ∀ y,LipschitzWith K (fun t => q (t,y))) :
    Nonempty (PlaneTestAxis q (planeT q) (1,0)) ∧ Measurable (planeT q) ∧ ∀ z,|planeT q z|≤K := by
  have hc : Continuous (Function.uncurry (fun y t : ℝ => q (t,y))) := hq.comp continuous_swap
  have he : MeasurableSet {z : TestPlane | DifferentiableAt ℝ (fun t => q (t,z.1)) z.2} :=
    measurableSet_of_differentiableAt_with_param ℝ hc
  have H := (Measure.ae_prod_iff_ae_ae (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) he).2 (Eventually.of_forall fun y => (h y).ae_differentiableAt_real)
  have D := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae H
  refine ⟨⟨⟨K,?_,?_⟩⟩,(measurable_deriv_with_param (f := fun y t => q (t,y)) hc).comp measurable_swap,fun z => norm_deriv_le_of_lipschitz (h z.2)⟩
  · intro z
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro a b
    simpa only [tline,dist_add_left] using (h z.2).dist_le_mul (z.1+a) (z.1+b)
  · filter_upwards [D] with z hz
    change DifferentiableAt ℝ (fun t => q (t,z.2)) z.1 at hz
    have H' := hz.hasDerivAt.comp_of_eq (0:ℝ) ((hasDerivAt_id (0:ℝ)).const_add z.1) (by simp)
    simpa only [tline,Function.comp_def,id_eq,add_zero,mul_one,planeT] using H'
end KS.Stability