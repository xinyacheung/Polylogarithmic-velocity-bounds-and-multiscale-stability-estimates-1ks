import KS.Stability.Clamped.ExponentialReturnJets
import KS.Stability.Clamped.FixedWeightEnergy
import KS.Stability.Clamped.ReverseFixedWeightEnergy

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

/-- Time integration of the inverse jet.  The curvature on the right is the
derivative of exp(β y)p, constructed from precisely the same p,dp,z. -/
theorem exp_return_time_integrals (μ : Measure ℝ)
    (p dp z : ℝ → CellL2)
    (hp : MemLp p 2 μ) (hdp : MemLp dp 2 μ) (hz : MemLp z 2 μ)
    (hjet : ∀ᵐ r ∂μ,CellZeroTraceJet (p r) (dp r) (z r))
    (d β k : ℝ) (hd : 0<d) (hk : 1≤k) (hβ : |β|≤d*k) :
    let X := fun r => cellExp β (p r)
    let Z := fun r => cellExp β (z r)+(2*β) • cellExp β (dp r)+β^2 • X r
    (∫ r,d⁻¹^2*‖cellExp β (dp r)‖^2 ∂μ)≤
      (∫ r,d⁻¹^4*‖Z r‖^2 ∂μ)+3*k^2*(∫ r,‖X r‖^2 ∂μ) ∧
    (∫ r,d⁻¹^4*‖cellExp β (z r)‖^2 ∂μ)≤
      9*(∫ r,d⁻¹^4*‖Z r‖^2 ∂μ)+9*k^4*(∫ r,‖X r‖^2 ∂μ) := by
  intro X Z
  have hX := hp.continuousLinearMap_comp (cellExp β)
  have hD := hdp.continuousLinearMap_comp (cellExp β)
  have hC := hz.continuousLinearMap_comp (cellExp β)
  have hZ : MemLp Z 2 μ := (hC.add (hD.const_smul (2*β))).add (hX.const_smul (β^2))
  have iX : Integrable (fun r => ‖X r‖^2) μ := hX.norm.integrable_sq
  have iD := hD.norm.integrable_sq
  have iC := hC.norm.integrable_sq
  have iZ := hZ.norm.integrable_sq
  have HB : ∀ᵐ r ∂μ,
      d⁻¹^2*‖cellExp β (dp r)‖^2≤d⁻¹^4*‖Z r‖^2+3*k^2*‖X r‖^2 ∧
      d⁻¹^4*‖cellExp β (z r)‖^2≤9*d⁻¹^4*‖Z r‖^2+9*k^4*‖X r‖^2 := by
    filter_upwards [hjet] with r hr
    exact exp_return_derivatives_bound hr d β k hd hk hβ
  constructor
  · have HI := integral_mono_ae (iD.const_mul (d⁻¹^2))
      ((iZ.const_mul (d⁻¹^4)).add (iX.const_mul (3*k^2))) (HB.mono (fun _ h => h.1))
    simp only [Pi.add_apply] at HI
    rw [integral_add (iZ.const_mul (d⁻¹^4)) (iX.const_mul (3*k^2))] at HI
    simpa only [integral_const_mul] using HI
  · have HI := integral_mono_ae (iC.const_mul (d⁻¹^4))
      ((iZ.const_mul (9*d⁻¹^4)).add (iX.const_mul (9*k^4))) (HB.mono (fun _ h => h.2))
    simp only [Pi.add_apply] at HI
    rw [integral_add (iZ.const_mul (9*d⁻¹^4)) (iX.const_mul (9*k^4))] at HI
    simpa only [integral_const_mul,mul_assoc] using HI

variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
  {s : ℝ} {l dw : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}

/-- Forward actual path: the unweighted first derivative is its Volterra
curvature, and the second derivative is its original curvature. -/
theorem actual_exp_return_time_integrals
    (W : ClampedEvolution φ hφ s l dw v e M f)
    (d β k : ℝ) (hd : 0<d) (hk : 1≤k) (hβ : |β|≤d*k) :
    let θ := projIcc 0 T.val T.property
    let E := fun r => ‖cellExp β (W.path (θ r))‖^2
    let Z := fixedWeightCurvature W (cellExpC β)
      (β • cellExpC β) (β^2 • cellExpC β)
    (∫ r,d⁻¹^2*‖cellExp β (cellVolterra (W.curvature r))‖^2 ∂timeMeasure T)≤
      (∫ r,d⁻¹^4*‖Z r‖^2 ∂timeMeasure T)+3*k^2*(∫ r,E r ∂timeMeasure T) ∧
    (∫ r,d⁻¹^4*‖cellExp β (W.curvature r)‖^2 ∂timeMeasure T)≤
      9*(∫ r,d⁻¹^4*‖Z r‖^2 ∂timeMeasure T)+9*k^4*(∫ r,E r ∂timeMeasure T) := by
  intro θ E Z
  have H := exp_return_time_integrals (timeMeasure T)
    (fun r => W.path (θ r)) (fun r => cellVolterra (W.curvature r)) W.curvature
    (actual_clamped_path_memLp W) (time_volterra_memLp _ (Lp.memLp W.curvature))
    (Lp.memLp W.curvature) (clamped_curvature_zero_trace_jet W) d β k hd hk hβ
  have hZ : ∀ᵐ r ∂timeMeasure T,Z r=
      cellExp β (W.curvature r)+(2*β) • cellExp β (cellVolterra (W.curvature r))+
        β^2 • cellExp β (W.path (θ r)) := by
    filter_upwards [fixed_weight_curvature_ae W (cellExpC β)
      (β • cellExpC β) (β^2 • cellExpC β)] with r hr
    simpa only [fixedWeightCurvatureProfile,cellExp,mulC_smul,smul_smul] using hr
  have hI := integral_congr_ae (hZ.mono (fun r hr => congrArg (fun z : CellL2 => d⁻¹^4*‖z‖^2) hr))
  dsimp only at H
  rw [← hI] at H
  exact H

/-- Reverse actual age path.  This uses its own age curvature and its own
weighted curvature; it does not identify a forward solution with an adjoint. -/
theorem reverse_exp_return_time_integrals
    (W : ReverseClampedEvolution φ hφ s l dw v e M f)
    (d β k : ℝ) (hd : 0<d) (hk : 1≤k) (hβ : |β|≤d*k) :
    let θ := projIcc 0 T.val T.property
    let E := fun r => ‖cellExp β (W.agePath (θ r))‖^2
    let Z := reverseWeightCurvature W (cellExpC β)
      (β • cellExpC β) (β^2 • cellExpC β)
    (∫ r,d⁻¹^2*‖cellExp β (cellVolterra (W.ageCurvature r))‖^2 ∂timeMeasure T)≤
      (∫ r,d⁻¹^4*‖Z r‖^2 ∂timeMeasure T)+3*k^2*(∫ r,E r ∂timeMeasure T) ∧
    (∫ r,d⁻¹^4*‖cellExp β (W.ageCurvature r)‖^2 ∂timeMeasure T)≤
      9*(∫ r,d⁻¹^4*‖Z r‖^2 ∂timeMeasure T)+9*k^4*(∫ r,E r ∂timeMeasure T) := by
  intro θ E Z
  have H := exp_return_time_integrals (timeMeasure T)
    (fun r => W.agePath (θ r)) (fun r => cellVolterra (W.ageCurvature r)) W.ageCurvature
    (reverse_age_path_memLp W) (time_volterra_memLp _ (Lp.memLp W.ageCurvature))
    (Lp.memLp W.ageCurvature) W.toCurvaturePath.zero_trace_jet d β k hd hk hβ
  have hZ : ∀ᵐ r ∂timeMeasure T,Z r=
      cellExp β (W.ageCurvature r)+(2*β) • cellExp β (cellVolterra (W.ageCurvature r))+
        β^2 • cellExp β (W.agePath (θ r)) := by
    filter_upwards [reverse_weight_curvature_ae W (cellExpC β)
      (β • cellExpC β) (β^2 • cellExpC β)] with r hr
    simpa only [reverseWeightCurvatureProfile,cellExp,mulC_smul,smul_smul] using hr
  have hI := integral_congr_ae (hZ.mono (fun r hr => congrArg (fun z : CellL2 => d⁻¹^4*‖z‖^2) hr))
  dsimp only at H
  rw [← hI] at H
  exact H

end KS.Stability
