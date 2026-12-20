import KS.Stability.Reverse.JointIMSSquares
import KS.Stability.Reverse.JointLocalMixedFlux
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- On a finite model cell the signed density of a continuous slope with an
a.e. bounded derivative is integrable against the clamped weak jet. -/
theorem reverse_joint_local_density_integrable (C q Y : ℝ → ℝ) (l u : ℝ)
    (cC : Continuous C) (cq : Continuous q) (cY : ContDiff ℝ 1 Y)
    (iQ : IntervalIntegrable (fun x => (deriv (deriv Y) x)^2) volume l u)
    (B : ℝ) (bound : ∀ᵐ x ∂volume.restrict (uIoc l u),|deriv C x|≤B) :
    IntervalIntegrable (fun x => jointSpatialDensity (C x) (deriv C x) (q x) (Y x) (deriv Y x) (deriv (deriv Y) x)) volume l u := by
  let Z := deriv (deriv Y)
  let F := fun x => C x^2*Y x
  let G := fun x => 2*C x*deriv Y x
  let D := fun x => deriv C x*Y x
  have cf : Continuous F := (cC.pow 2).mul cY.continuous
  have cg : Continuous G := (continuous_const.mul cC).mul cY.continuous_deriv_one
  have id₂ : IntervalIntegrable (fun x => D x^2) volume l u := by
    have I := ((cY.continuous.pow 2).intervalIntegrable (μ:=volume) l u).const_mul (B^2)
    apply I.mono_fun' ((((measurable_deriv C).mul cY.continuous.measurable).pow_const 2).aestronglyMeasurable)
    filter_upwards [bound] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    change (deriv C x*Y x)^2≤B^2*(Y x)^2
    rw [mul_pow]
    simpa only [sq_abs] using mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx 2) (sq_nonneg (Y x))
  have posSq : IntervalIntegrable (fun x => (G x+D x)^2) volume l u := by
    have I := (((cg.pow 2).intervalIntegrable (μ:=volume) l u).add id₂).const_mul 2
    apply I.mono_fun' ((cg.measurable.add ((measurable_deriv C).mul cY.continuous.measurable)).pow_const 2).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    change (G x+D x)^2≤2*((G x)^2+(D x)^2)
    nlinarith only [sq_nonneg (G x-D x)]
  have negSq : IntervalIntegrable (fun x => (Z x+F x)^2) volume l u := by
    have I := (iQ.add ((cf.pow 2).intervalIntegrable (μ:=volume) l u)).const_mul 2
    apply I.mono_fun' (((measurable_deriv _).add cf.measurable).pow_const 2).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    change (Z x+F x)^2≤2*((Z x)^2+(F x)^2)
    nlinarith only [sq_nonneg (Z x-F x)]
  exact ((((negSq.neg.add posSq).add ((cY.continuous_deriv_one.pow 2).intervalIntegrable l u)).sub
    (((cC.mul cY.continuous).pow 2).intervalIntegrable l u)).add
    (((cq.mul (cY.continuous.pow 2)).div_const 2).intervalIntegrable l u))
end KS.Stability
