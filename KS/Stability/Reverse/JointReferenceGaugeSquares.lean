import KS.Stability.Reverse.JointPureWeakJet
import KS.Stability.Reverse.JointCoreMomentPrice
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

private theorem ref_gauge_squares {w : ℝ} (hw : w≤1) (a da f g h : ℝ) :
    let T := 2*a*g+(da-2*a^2)*f
    w*((h-T)^2+T^2)≤2*h^2+((48*a^4+12*da^2)*f^2+24*a^2*g^2) := by
  intro T
  have H := mul_le_mul_of_nonneg_right hw (add_nonneg (sq_nonneg (h-T)) (sq_nonneg T))
  have C : ((da-2*a^2)*f)^2 ≤ (2*da^2+8*a^4)*f^2 := by
    nlinarith only [sq_nonneg ((da+2*a^2)*f)]
  have B : T^2≤8*a^2*g^2+2*((da-2*a^2)*f)^2 := by
    dsimp only [T]
    nlinarith only [sq_nonneg (2*a*g-(da-2*a^2)*f)]
  nlinarith only [H,C,B,sq_nonneg (h+T)]

/-- Express both gauge squares using the very same F and F″ as the static reference. -/
theorem reverse_joint_reference_gauge_squares (b F : ℝ → ℝ)
    (cb : ContDiff ℝ 2 b) (df : Differentiable ℝ F)
    (dd : ∀ᵐ x ∂volume,DifferentiableAt ℝ (deriv F) x)
    (hw : ∀ x,(Real.exp (-b x))^2≤1) :
    let a := deriv b
    let Y := fun x => Real.exp (-b x)*F x
    ∀ᵐ x ∂volume,
      (deriv (deriv Y) x+(a x)^2*Y x)^2+(2*a x*deriv Y x+deriv a x*Y x)^2 ≤
        2*(deriv (deriv F) x)^2+((48*(a x)^4+12*(deriv a x)^2)*(F x)^2+24*(a x)^2*(deriv F x)^2) := by
  intro a Y
  have db := cb.differentiable (by decide)
  filter_upwards [dd] with x hx
  have D₁ := (derivative_exp_weight_mul (s:= -1) (db x).hasDerivAt (df x).hasDerivAt).deriv
  have D₂ := (derivative2_exp_weight_mul (-1) x db df (cb.differentiable_deriv_two x) hx).deriv
  simp only [neg_one_mul] at D₁ D₂
  dsimp only [Y,a]
  rw [D₁,D₂]
  apply le_trans (le_of_eq ?_) (ref_gauge_squares (hw x) (deriv b x) (deriv (deriv b) x) (F x) (deriv F x) (deriv (deriv F) x))
  ring
end KS.Stability
