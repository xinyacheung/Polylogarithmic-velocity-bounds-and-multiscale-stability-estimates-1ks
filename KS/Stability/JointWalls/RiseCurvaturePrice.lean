import KS.Stability.JointWalls.ShortRiseCore
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Each steep positive slope spends true background curvature energy on
one forward interval, using only two velocity samples to bound its net rise. -/
theorem joint_wall_rise_curvature_price (U : ℝ→ℝ) {s h η : ℝ}
    (smooth : ContDiff ℝ 2 U) (hp : 0<h) (ep : 0≤η) (slope : η≤deriv U s)
    (ends : U (s+h)-U s≤η*h/2) :
    η^2/(4*h)≤∫ x in s..s+h,(deriv (deriv U) x)^2 := by
  have lt : s<s+h:=lt_add_of_pos_right _ hp
  have df:=smooth.differentiable (by norm_num)
  obtain ⟨z,hz,eqn⟩:=exists_deriv_eq_slope U lt df.continuous.continuousOn df.differentiableOn
  have low : deriv U z≤η/2:=by
    rw [eqn,add_sub_cancel_left]
    exact (div_le_iff₀ hp).mpr (by linarith only [ends])
  let J:=deriv (deriv U)
  have cj : Continuous J:=smooth.deriv'.continuous_deriv_one
  let k:=η/(2*h)
  have kp : 0≤k:=div_nonneg ep (by positivity)
  have fk : IntervalIntegrable (fun x=>(-2*k)*J x-k^2) volume s z:=
    ((continuous_const.mul cj).sub continuous_const).intervalIntegrable ..
  have sqle:=intervalIntegral.integral_mono_on (μ:=volume) hz.1.le fk ((cj.pow 2).intervalIntegrable ..)
    (fun x _=>show (-2*k)*J x-k^2≤(J x)^2 by nlinarith only [sq_nonneg (J x+k)])
  change (∫ x in s..z,(-2*k)*J x-k^2)≤∫ x in s..z,(J x)^2 at sqle
  rw [intervalIntegral.integral_sub (f:=fun x=>(-2*k)*J x) (g:=fun _=>k^2) ((continuous_const.mul cj).intervalIntegrable ..)
    (continuous_const.intervalIntegrable ..),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul] at sqle
  have FTC : (∫ x in s..z,J x)=deriv U z-deriv U s:=intervalIntegral.integral_deriv_eq_sub
    (fun x _=>smooth.differentiable_deriv_two x) (cj.intervalIntegrable ..)
  rw [FTC] at sqle
  have charge : k*η-h*k^2≤∫ x in s..z,(J x)^2:=by
    nlinarith only [sqle,mul_nonneg kp (sub_nonneg.mpr slope),mul_nonneg kp (sub_nonneg.mpr low),
      mul_nonneg (sub_nonneg.mpr hz.2.le) (sq_nonneg k)]
  have price : η^2/(4*h)=k*η-h*k^2:=by dsimp only [k];field_simp;ring
  rw [price]
  exact charge.trans (intervalIntegral.integral_mono_interval le_rfl hz.1.le hz.2.le
    (.of_forall fun x=>sq_nonneg _) ((cj.pow 2).intervalIntegrable ..))
end KS.Stability