import KS.Stability.Estimates.ReferenceCellResidualBudget
open Filter MeasureTheory
namespace KS.Stability

/-- Only the two external clamped values enter the shoulder gradient charge. -/
theorem reverse_joint_clamped_gradient_price (F : ℝ → ℝ) {l u W η : ℝ} (lu : l≤u)
    (wp : 0≤W) (ep : 0<η) (cf : ContDiff ℝ 1 F)
    (af : AbsolutelyContinuousOnInterval (deriv F) l u)
    (iq : IntervalIntegrable (fun x => (deriv (deriv F) x)^2) volume l u)
    (mix : IntervalIntegrable (fun x => F x*deriv (deriv F) x) volume l u)
    (fl : F l=0) (fu : F u=0) :
    W*(∫ x in l..u,(deriv F x)^2)≤η*(∫ x in l..u,(deriv (deriv F) x)^2)+
      ((W/2)^2/η)*(∫ x in l..u,(F x)^2) := by
  have ig : IntervalIntegrable (fun x => (deriv F x)^2) volume l u := (cf.continuous_deriv_one.pow 2).intervalIntegrable (μ:=volume) l u
  have iF : IntervalIntegrable (fun x => (F x)^2) volume l u := (cf.continuous.pow 2).intervalIntegrable (μ:=volume) l u
  have hErr : IntervalIntegrable (fun x => 2*(W/2)*(deriv F x)^2-0*(F x)^2/2) volume l u := by
    simpa only [zero_mul,zero_div,sub_zero] using ig.const_mul (2*(W/2))
  have p := reference_cell_residual_budget F (fun _ => W/2) (fun _ => 0) lu
    (cf.differentiable (by decide)) cf.contDiffOn.absolutelyContinuousOnInterval af fl fu iF ig iq mix hErr (W/2) 0 η ep
    (by positivity : 0≤W/2) (Eventually.of_forall fun _ _ => (abs_of_nonneg (by positivity : 0≤W/2)).le)
    (Eventually.of_forall fun _ _ => abs_zero.le)
  simpa only [zero_mul,zero_div,sub_zero,add_zero,intervalIntegral.integral_const_mul,
    show 2*(W/2)=W by ring] using p
end KS.Stability
