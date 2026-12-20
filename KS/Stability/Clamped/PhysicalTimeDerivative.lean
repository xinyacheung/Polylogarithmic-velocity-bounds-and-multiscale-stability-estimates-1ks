import KS.Stability.Estimates.CellCurvatureGenerator
import KS.Stability.Estimates.CurvatureForceIntegrable
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}

/-- The distributional time derivative of the same physical clamped path in its
curvature dual coordinates is represented by an L² time profile. -/
theorem clamped_physical_time_derivative (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (hs : 0<s) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t) (v e M : ℝ) (f : CellL2)
    (W : ClampedEvolution φ hφ s l d v e M f) :
    ∃ B : GreenFamily T,
      let θ := projIcc 0 T.val T.property
      let F := fun r => B (θ r) (W.curvature r)
      MemLp F 2 (timeMeasure T) ∧
      ∀ t : TimeInterval T, cellResolventD2 (W.path t-f)=∫ r in (0:ℝ)..t.val,F r := by
  obtain ⟨b,c,hc⟩ := clamped_lower_coefficients φ hφ s hs l d hd v e
  have H := physical_green_trace φ hφ s l d hd v e M f W b c hc
  let A := curvatureGenerator d hd b c
  let B : GreenFamily T := ⟨fun t => curvatureProjection.comp (A t),
    continuous_const.clm_comp A.continuous⟩
  let θ := projIcc 0 T.val T.property
  let F := fun r => A (θ r) (W.curvature r)
  have hz : ∀ᵐ r ∂timeMeasure T,W.path (θ r)=curvatureReconstruct (W.curvature r) :=
    (clamped_curvature_slices W).mono (fun _ h => h.1)
  refine ⟨B,time_operator_memLp B W.curvature,fun t => ?_⟩
  have hI : IntervalIntegrable F volume 0 t.val := time_operator_integrable A W.curvature t
  have eqn := curvature_dual_integral (W.path t-f) F t.property.1 hI (fun q => by
    refine (green_trace_curvature_equation d hd b c H W.curvature hz q t).trans ?_
    rw [intervalIntegral.integral_of_le t.property.1,intervalIntegral.integral_of_le t.property.1]
    apply integral_congr_ae
    have hz' := ae_mono (Measure.restrict_mono_set (μ := (volume : Measure ℝ)) (Ioc_subset_Ioc_right t.property.2)) hz
    filter_upwards [hz'] with r hr
    rw [hr]; exact (curvature_generator_pair d hd b c (θ r) (W.curvature r) q).symm)
  refine eqn.trans ?_
  rw [intervalIntegral.integral_of_le t.property.1,intervalIntegral.integral_of_le t.property.1]
  exact (ContinuousLinearMap.integral_comp_comm curvatureProjection hI.1).symm
end KS.Stability