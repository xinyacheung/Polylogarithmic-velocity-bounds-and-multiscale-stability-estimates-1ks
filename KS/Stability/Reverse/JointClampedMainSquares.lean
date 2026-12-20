import KS.Stability.Reverse.JointLocalDensityIntegrable
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem reverse_joint_clamped_main_squares (Y b : ℝ → ℝ) (l u : ℝ)
    (cy : ContDiff ℝ 1 Y) (cb : ContDiff ℝ 2 b)
    (iq : IntervalIntegrable (fun x => (deriv (deriv Y) x)^2) volume l u) :
    let a := deriv b
    IntervalIntegrable (fun x => (deriv (deriv Y) x+(a x)^2*Y x)^2+(2*a x*deriv Y x+deriv a x*Y x)^2) volume l u := by
  intro a
  let F := fun x => (a x)^2*Y x
  have ca := cb.differentiable_deriv_two.continuous
  have da : Continuous (deriv a) := cb.deriv'.continuous_deriv_one
  have cf : Continuous F := (ca.pow 2).mul cy.continuous
  have posSq : Continuous (fun x => (2*a x*deriv Y x+deriv a x*Y x)^2) :=
    (((continuous_const.mul ca).mul cy.continuous_deriv_one).add (da.mul cy.continuous)).pow 2
  have negSq : IntervalIntegrable (fun x => (deriv (deriv Y) x+F x)^2) volume l u := by
    have I := (iq.add ((cf.pow 2).intervalIntegrable (μ:=volume) l u)).const_mul 2
    apply I.mono_fun' (((measurable_deriv _).add cf.measurable).pow_const 2).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    change (deriv (deriv Y) x+F x)^2≤2*((deriv (deriv Y) x)^2+(F x)^2)
    nlinarith only [sq_nonneg (deriv (deriv Y) x-F x)]
  exact negSq.add (posSq.intervalIntegrable l u)
end KS.Stability
