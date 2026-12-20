import KS.Stability.Clamped.ExponentialReturnTime
import KS.Stability.PhysicalSpace.ActualForwardReservedGraph
import KS.Stability.PhysicalSpace.ActualDaviesShellCost
import KS.Stability.Estimates.ShellGraphSquare

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

theorem cell_exp_zero (p : CellL2) : cellExp 0 p=p := by
  apply Lp.ext
  filter_upwards [cell_mulC_ae (cellExpC 0) p] with x hx
  change (cellMulC (cellExpC 0) p) x=p x
  rw [hx]
  simp only [cellExpC,ContinuousMap.coe_mk,zero_mul,Real.exp_zero,one_mul]

variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
  {s left d v M : ℝ} {f : CellL2}
  (W : ClampedEvolution φ hφ s (affineWall T left v)
    (ContinuousMap.const (TimeInterval T) d) v 0 M f)

/-- The actual untilted child graph over the full physical window.  Its time
factor is absorbed by the mass reserved in the same energy graph, not by
discarding the curvature and then integrating a state bound. -/
theorem actual_child_graph_rate (hs : 0<s) (hd : 0<d)
    (k : ℝ) (hk : 1≤k)
    (hU : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      |physicalKSHeightSlope φ hφ (s+t.val)
        (affineWall T left v t+d*y.val)-v|≤k^3) :
    let θ := projIcc 0 T.val T.property
    let X := fun r => childJetNorm d (W.path (θ r))
      (cellVolterra (W.curvature r)) (W.curvature r)
    (∫ r,(X r)^2 ∂timeMeasure T)≤39*‖f‖^2*Real.exp (129*k^4*T.val) := by
  intro θ X
  have hβ : |(0:ℝ)|≤d*k := by
    simpa only [abs_zero] using mul_nonneg hd.le (le_trans zero_le_one hk)
  let Z := fixedWeightCurvature W (cellExpC 0)
    ((0:ℝ) • cellExpC 0) ((0:ℝ)^2 • cellExpC 0)
  let A := fun r => d⁻¹^4*‖W.curvature r‖^2+k^4*‖W.path (θ r)‖^2
  have h0 (p : CellL2) : cellMulC (cellExpC 0) p=p := cell_exp_zero p
  have hm0 (p : CellL2) : cellMulC (0 : C(ℝ,ℝ)) p=0 := by
    simpa only [zero_smul] using mulC_smul 0 (cellExpC 0) p
  have hZ : ∀ᵐ r ∂timeMeasure T,Z r=W.curvature r := by
    filter_upwards [fixed_weight_curvature_ae W (cellExpC 0)
      ((0:ℝ) • cellExpC 0) ((0:ℝ)^2 • cellExpC 0)] with r hr
    simpa only [Z,fixedWeightCurvatureProfile,zero_pow (by decide : (2:ℕ)≠0),
      zero_smul,smul_zero,add_zero,h0,hm0] using hr
  have HG := actual_forward_reserved_graph W hs hd 0 k hk hβ hU T.val ⟨T.property,le_rfl⟩
  change ‖cellExp 0 (W.path (θ T.val))‖^2+
      (∫ r in (0:ℝ)..T.val,d⁻¹^4*‖Z r‖^2+k^4*‖cellExp 0 (W.path (θ r))‖^2)≤
      ‖cellExp 0 f‖^2*Real.exp ((128*k^4+k^4)*T.val) at HG
  simp only [cell_exp_zero] at HG
  rw [intervalIntegral.integral_of_le T.property] at HG
  have hI : (∫ r,d⁻¹^4*‖Z r‖^2+k^4*‖W.path (θ r)‖^2 ∂timeMeasure T)=
      ∫ r,A r ∂timeMeasure T := by
    apply integral_congr_ae
    filter_upwards [hZ] with r hr
    simp only [hr,A]
  rw [hI,show 128*k^4+k^4=129*k^4 by ring] at HG
  have hAB : (∫ r,A r ∂timeMeasure T)≤‖f‖^2*Real.exp (129*k^4*T.val) := by
    linarith only [HG,sq_nonneg ‖W.path (θ T.val)‖]
  have hp := actual_clamped_path_memLp W
  have hdp := time_volterra_memLp _ (Lp.memLp W.curvature)
  have hz := Lp.memLp W.curvature
  have hX : MemLp X 2 (timeMeasure T) := by
    have HH := (hp.norm.add (hdp.norm.const_smul (d⁻¹))).add (hz.norm.const_smul ((d^2)⁻¹))
    change MemLp (fun r => ‖W.path (θ r)‖+d⁻¹*‖cellVolterra (W.curvature r)‖+
      (d^2)⁻¹*‖W.curvature r‖) 2 (timeMeasure T) at HH
    simpa only [X,childJetNorm,div_eq_mul_inv,mul_comm] using HH
  have iX : Integrable (fun r => (X r)^2) (timeMeasure T) := hX.integrable_sq
  have iA : Integrable A (timeMeasure T) :=
    (hz.norm.integrable_sq.const_mul (d⁻¹^4)).add (hp.norm.integrable_sq.const_mul (k^4))
  have hpoint : ∀ᵐ r ∂timeMeasure T,(X r)^2≤39*A r := by
    filter_upwards [clamped_curvature_zero_trace_jet W] with r hr
    have HB := exp_return_derivatives_bound hr d 0 k hd hk hβ
    simp only [cell_exp_zero,mul_zero,zero_pow (by decide : (2:ℕ)≠0),zero_smul,add_zero] at HB
    have h1 : (d⁻¹*‖cellVolterra (W.curvature r)‖)^2≤
        d⁻¹^4*‖W.curvature r‖^2+3*k^2*‖W.path (θ r)‖^2 := by
      simpa only [mul_pow] using HB.1
    have h2 : (d⁻¹^2*‖W.curvature r‖)^2≤
        9*(d⁻¹^4*‖W.curvature r‖^2)+9*k^4*‖W.path (θ r)‖^2 := by
      simpa only [mul_pow,← pow_mul,mul_assoc] using HB.2
    have HS := unweighted_shell_graph_square k ‖W.path (θ r)‖
      (d⁻¹*‖cellVolterra (W.curvature r)‖) (d⁻¹^2*‖W.curvature r‖)
      (d⁻¹^4*‖W.curvature r‖^2) hk (by positivity)
      (norm_nonneg _) (by positivity) (by positivity) h1 h2
    simpa only [X,childJetNorm,A,div_eq_mul_inv,inv_pow,mul_comm] using HS
  have HI := integral_mono_ae iX (iA.const_mul 39) hpoint
  rw [integral_const_mul] at HI
  nlinarith only [HI,hAB]

end KS.Stability
