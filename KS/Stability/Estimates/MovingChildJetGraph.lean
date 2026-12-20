import KS.Stability.Estimates.MovingUntiltedReserved
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
theorem moving_child_jet_graph {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}
    (W : ClampedEvolution φ hφ s l d v e M f) (hs : 0<s) (hd : ∀ t,0<d t)
    (u k : ℝ) (hk : 1≤k) (hU : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      |physicalKSHeightSlope φ hφ (s+t.val) (l t+d t*y.val)-u|≤k^3) :
    let θ := projIcc 0 T.val T.property
    let X := fun r => childJetNorm (d (θ r)) (W.path (θ r)) (cellVolterra (W.curvature r)) (W.curvature r)
    MemLp X 2 (timeMeasure T) ∧ (∫ r,(X r)^2 ∂timeMeasure T)≤39*‖f‖^2*Real.exp (129*k^4*T.val) := by
  intro θ X
  let c : C(TimeInterval T,ℝ) := ⟨fun t => (d t)⁻¹,d.continuous.inv₀ (fun t => (hd t).ne')⟩
  let c2 : C(TimeInterval T,ℝ) := c*c
  have hp := actual_clamped_path_memLp W
  have hz := Lp.memLp W.curvature
  have h1 := (time_scalar_memLp c _ (time_volterra_memLp _ hz)).norm
  have h2 := (time_scalar_memLp c2 _ hz).norm
  have hX : MemLp X 2 (timeMeasure T) := by
    have H := (hp.norm.add h1).add h2
    change MemLp (fun r => ‖W.path (θ r)‖+‖(d (θ r))⁻¹ • cellVolterra (W.curvature r)‖+
      ‖((d (θ r))⁻¹*(d (θ r))⁻¹) • (W.curvature r)‖) 2 (timeMeasure T) at H
    have habs (r : ℝ) : |d (θ r)|=d (θ r) := abs_of_pos (hd _)
    simpa only [X,childJetNorm,norm_smul,Real.norm_eq_abs,abs_mul,abs_inv,habs,
      div_eq_mul_inv,inv_pow,pow_two,mul_inv_rev,mul_comm] using H
  refine ⟨hX,?_⟩
  let A := fun r => (d (θ r))⁻¹^4*‖W.curvature r‖^2+k^4*‖W.path (θ r)‖^2
  have iA : Integrable A (timeMeasure T) :=
    (width_curvature_integrable d hd W.curvature).add (hp.norm.integrable_sq.const_mul (k^4))
  have HB := moving_untilted_reserved W hs hd u k hk hU T.val ⟨T.property,le_rfl⟩
  rw [intervalIntegral.integral_of_le T.property] at HB
  have HB' : (∫ r,A r ∂timeMeasure T)≤‖f‖^2*Real.exp (129*k^4*T.val) := by
    change ‖W.path (θ T.val)‖^2+_≤_ at HB
    linarith only [HB,sq_nonneg ‖W.path (θ T.val)‖]
  have point : ∀ᵐ r ∂timeMeasure T,(X r)^2≤39*A r := by
    filter_upwards [clamped_curvature_zero_trace_jet W] with r hj
    let w := d (θ r)
    have hw : 0<w := hd _
    have hβ : |(0:ℝ)|≤w*k := by rw [abs_zero]; exact mul_nonneg hw.le (zero_le_one.trans hk)
    have hdj := exp_return_derivatives_bound hj w 0 k hw hk hβ
    simp only [cell_exp_zero,mul_zero,zero_pow (by decide : (2:ℕ)≠0),zero_smul,add_zero] at hdj
    have b1 : (w⁻¹*‖cellVolterra (W.curvature r)‖)^2≤w⁻¹^4*‖W.curvature r‖^2+3*k^2*‖W.path (θ r)‖^2 := by
      simpa only [mul_pow] using hdj.1
    have b2 : (w⁻¹^2*‖W.curvature r‖)^2≤9*(w⁻¹^4*‖W.curvature r‖^2)+9*k^4*‖W.path (θ r)‖^2 := by
      simpa only [mul_pow,← pow_mul,mul_assoc] using hdj.2
    have H := unweighted_shell_graph_square k ‖W.path (θ r)‖
      (w⁻¹*‖cellVolterra (W.curvature r)‖) (w⁻¹^2*‖W.curvature r‖) (w⁻¹^4*‖W.curvature r‖^2)
      hk (by positivity) (norm_nonneg _) (by positivity) (by positivity) b1 b2
    simpa only [X,A,childJetNorm,w,div_eq_mul_inv,inv_pow,mul_comm] using H
  have HH := integral_mono_ae hX.integrable_sq (iA.const_mul 39) point
  rw [integral_const_mul] at HH
  nlinarith only [HH,HB']
end KS.Stability