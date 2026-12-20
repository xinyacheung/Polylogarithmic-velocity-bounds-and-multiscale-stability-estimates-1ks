import KS.Stability.Reverse.JointReferenceGaugeSquares
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- The extra Y″ debit arising when spending the mixed-gradient flux is also
paid by the reference curvature and the same two lower-order moment weights. -/
theorem reverse_joint_reference_all_squares (b F : ℝ → ℝ)
    (cb : ContDiff ℝ 2 b) (df : Differentiable ℝ F)
    (dd : ∀ᵐ x ∂volume,DifferentiableAt ℝ (deriv F) x)
    (hw : ∀ x,(Real.exp (-b x))^2≤1) :
    let a := deriv b
    let Y := fun x => Real.exp (-b x)*F x
    ∀ᵐ x ∂volume,
      (deriv (deriv Y) x+(a x)^2*Y x)^2+(2*a x*deriv Y x+deriv a x*Y x)^2+(deriv (deriv Y) x)^2 ≤
        6*(deriv (deriv F) x)^2+((146*(a x)^4+36*(deriv a x)^2)*(F x)^2+72*(a x)^2*(deriv F x)^2) := by
  intro a Y
  have E := reverse_joint_reference_gauge_squares b F cb df dd hw
  filter_upwards [E] with x hx
  let z := deriv (deriv Y) x
  let v := (a x)^2*Y x
  let L := z+v
  let P := 2*a x*deriv Y x+deriv a x*Y x
  change L^2+P^2 ≤ 2*(deriv (deriv F) x)^2+((48*(a x)^4+12*(deriv a x)^2)*(F x)^2+24*(a x)^2*(deriv F x)^2) at hx
  change L^2+P^2+z^2≤_
  have mz : z^2≤2*L^2+2*v^2 := by dsimp only [L]; nlinarith only [sq_nonneg (z+2*v)]
  have my : (Y x)^2≤(F x)^2 := by
    change (Real.exp (-b x)*F x)^2≤_
    rw [mul_pow]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw x) (sq_nonneg (F x))
  have bnd : v^2≤(a x)^4*(F x)^2 := by
    dsimp only [v]
    rw [mul_pow,←pow_mul]
    exact mul_le_mul_of_nonneg_left my (show 0≤(a x)^4 by positivity)
  nlinarith only [hx,mz,bnd,sq_nonneg P]
end KS.Stability
