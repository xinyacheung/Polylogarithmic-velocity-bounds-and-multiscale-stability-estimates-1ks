import KS.Stability.Clamped.PhysicalTimeDerivative
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}
theorem green_energy_time_law (d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t)
    (b c : C(TimeInterval T,CellCoeffs)) (w : TimeInterval T → CellL2) (f : CellL2)
    (H : GreenTrace (greenGenerator d hd b c) w f) (Z : TimeL2 T)
    (hz : ∀ᵐ r ∂timeMeasure T,w (projIcc 0 T.val T.property r)=curvatureReconstruct (Z r)) :
    ∃ B : GreenFamily T,
      let θ := projIcc 0 T.val T.property
      let F := fun r => B (θ r) (Z r)
      MemLp F 2 (timeMeasure T) ∧
      ∀ t : TimeInterval T, cellResolventD2 (w t-f)=∫ r in (0:ℝ)..t.val,F r := by
  let A := curvatureGenerator d hd b c
  let B : GreenFamily T := ⟨fun t => curvatureProjection.comp (A t),
    continuous_const.clm_comp A.continuous⟩
  let θ := projIcc 0 T.val T.property
  let F := fun r => A (θ r) (Z r)
  refine ⟨B,time_operator_memLp B Z,fun t => ?_⟩
  have hI : IntervalIntegrable F volume 0 t.val := time_operator_integrable A Z t
  have eqn := curvature_dual_integral (w t-f) F t.property.1 hI (fun q => by
    refine (green_trace_curvature_equation d hd b c H Z hz q t).trans ?_
    rw [intervalIntegral.integral_of_le t.property.1,intervalIntegral.integral_of_le t.property.1]
    apply integral_congr_ae
    have hz' := ae_mono (Measure.restrict_mono_set (μ := (volume : Measure ℝ)) (Ioc_subset_Ioc_right t.property.2)) hz
    filter_upwards [hz'] with r hr
    rw [hr]; exact (curvature_generator_pair d hd b c (θ r) (Z r) q).symm)
  refine eqn.trans ?_
  rw [intervalIntegral.integral_of_le t.property.1,intervalIntegral.integral_of_le t.property.1]
  exact (ContinuousLinearMap.integral_comp_comm curvatureProjection hI.1).symm
end KS.Stability
