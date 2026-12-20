import KS.Stability.Clamped.PhysicalGreenTrace
import KS.Stability.Clamped.CurvatureSlices
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}
theorem green_trace_curvature_equation (d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t)
    (b c : C(TimeInterval T,CellCoeffs)) {w : TimeInterval T → CellL2} {f : CellL2}
    (h : GreenTrace (greenGenerator d hd b c) w f) (Z : TimeL2 T)
    (hz : ∀ᵐ r ∂timeMeasure T,w (projIcc 0 T.val T.property r)=curvatureReconstruct (Z r))
    (q : CellL2) (t : TimeInterval T) :
    let θ := projIcc 0 T.val T.property
    inner ℝ (w t-f) (cellResolvent q)=∫ r in (0:ℝ)..t.val,
      (-(d (θ r))⁻¹^4)*inner ℝ (Z r) (cellResolventD2 q)+inner ℝ (w (θ r)) (greenLower d hd b c (θ r) q) := by
  intro θ
  let A := greenGenerator d hd b c
  have H := h.equation t
  have hI := (h.integrable 0 t.val).1
  have hR : inner ℝ (w t-f) (cellResolvent q)=inner ℝ q (∫ r in (0:ℝ)..t.val,greenForce A w r) := by
    rw [← H,← map_sub,← resolvent_symmetric,real_inner_comm q]
  rw [hR,intervalIntegral.integral_of_le t.property.1,intervalIntegral.integral_of_le t.property.1,
    ← integral_inner (𝕜 := ℝ) hI q]
  apply integral_congr_ae
  have hZ := ae_mono (Measure.restrict_mono_set (μ := (volume : Measure ℝ)) (Ioc_subset_Ioc_right t.property.2)) hz
  filter_upwards [hZ] with r hr
  have zq : inner ℝ (w (θ r)) q=inner ℝ (Z r) (cellResolventD2 q) := by
    rw [hr]; exact ContinuousLinearMap.adjoint_inner_left _ _ _
  change inner ℝ q ((ContinuousLinearMap.adjoint (A (θ r))) (w (θ r)))=_
  rw [ContinuousLinearMap.adjoint_inner_right,real_inner_comm (w (θ r))]
  change inner ℝ (w (θ r)) ((-(d (θ r))⁻¹^4) • q+greenLower d hd b c (θ r) q)=_
  rw [inner_add_right,real_inner_smul_right,zq]

end KS.Stability