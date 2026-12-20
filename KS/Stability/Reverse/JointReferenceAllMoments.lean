import KS.Stability.Reverse.JointReferenceAllSquares
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem reverse_joint_reference_all_moments (b F : ℝ → ℝ) {l u ξ : ℝ}
    (hξ : ξ∈Icc l u) (cb : ContDiff ℝ 2 b) (df : Differentiable ℝ F)
    (dd : ∀ᵐ x ∂volume,DifferentiableAt ℝ (deriv F) x)
    (hw : ∀ x,(Real.exp (-b x))^2≤1)
    (hf : AbsolutelyContinuousOnInterval F l u) (hd : AbsolutelyContinuousOnInterval (deriv F) l u)
    (iq : IntervalIntegrable (fun x => (deriv (deriv F) x)^2) volume l u) :
    let a := deriv b
    let Y := fun x => Real.exp (-b x)*F x
    let S := fun x => (deriv (deriv Y) x+(a x)^2*Y x)^2+(2*a x*deriv Y x+deriv a x*Y x)^2+(deriv (deriv Y) x)^2
    let U := fun x => 146*(a x)^4+36*(deriv a x)^2
    let V := fun x => 72*(a x)^2
    let r := fun x => |x-ξ|
    let E := ∫ x in l..u,(deriv (deriv F) x)^2
    (∫ x in l..u,S x)≤3*(∫ x in l..u,U x)*(F ξ)^2+
      (6*(∫ x in l..u,U x*(r x)^2)+2*(∫ x in l..u,V x))*(deriv F ξ)^2+
      (6+6*(∫ x in l..u,U x*(r x)^3)+2*(∫ x in l..u,V x*r x))*E := by
  intro a Y S U V r E
  have ca := cb.differentiable_deriv_two.continuous
  have da : Continuous (deriv a) := cb.deriv'.continuous_deriv_one
  have cu : Continuous U := (continuous_const.mul (ca.pow 4)).add (continuous_const.mul (da.pow 2))
  have cv : Continuous V := continuous_const.mul (ca.pow 2)
  have ci : ContinuousOn (fun x => U x*(F x)^2+V x*(deriv F x)^2) (uIcc l u) :=
    (cu.continuousOn.mul (hf.continuousOn.pow 2)).add (cv.continuousOn.mul (hd.continuousOn.pow 2))
  have maj := reverse_joint_reference_all_squares b F cb df dd hw
  have my : Measurable Y := ((Real.continuous_exp.comp cb.continuous.neg).mul df.continuous).measurable
  have ms : Measurable S :=
    ((((measurable_deriv _).add ((ca.measurable.pow_const 2).mul my)).pow_const 2).add
      (((measurable_const.mul ca.measurable).mul (measurable_deriv _) |>.add (da.measurable.mul my)).pow_const 2)).add ((measurable_deriv _).pow_const 2)
  have iS : IntervalIntegrable S volume l u := ((iq.const_mul 6).add ci.intervalIntegrable).mono_fun' ms.aestronglyMeasurable (by
    filter_upwards [ae_restrict_of_ae (s:=uIoc l u) maj] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤S x by dsimp only [S]; positivity)]
    exact hx)
  have H := intervalIntegral.integral_mono_ae (hξ.1.trans hξ.2) iS ((iq.const_mul 6).add ci.intervalIntegrable)
    (reverse_joint_reference_all_squares b F cb df dd hw)
  rw [intervalIntegral.integral_add (iq.const_mul 6) ci.intervalIntegrable,intervalIntegral.integral_const_mul] at H
  have D := reverse_joint_core_moment_price F U V hξ hf hd iq (cu.intervalIntegrable l u) (cv.intervalIntegrable l u)
    (fun x _ => by dsimp only [U,V]; constructor <;> positivity)
  change _≤6*E+(∫ x in l..u,U x*(F x)^2+V x*(deriv F x)^2) at H
  dsimp only at D
  dsimp only [r,E] at *
  linarith only [H,D]
end KS.Stability




