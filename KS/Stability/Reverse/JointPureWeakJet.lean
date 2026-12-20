import KS.Stability.PhysicalSpace.LinearizedHeightWeakJet
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Recover the model's weak test from a genuine clamped H² column.
Only its a.e. second derivative is used when undoing the gauge. -/
theorem reverse_joint_pure_weak_jet (b Y m : ℝ → ℝ)
    (hb : ContDiff ℝ 2 b) (hY : Differentiable ℝ Y)
    (hD : ∀ᵐ x ∂volume,DifferentiableAt ℝ (deriv Y) x) :
    let a := deriv b
    let F := fun x => Real.exp (b x)*Y x
    ∀ᵐ x ∂volume,
      -(deriv (deriv Y) x+(a x)^2*Y x)^2+(2*a x*deriv Y x+deriv a x*Y x)^2+
        (deriv Y x)^2-(a x*Y x)^2+m x*(Y x)^2=
      linearizedHeightWeakJetDensity (b x) (a x) (deriv a x) (m x)
        (F x) (deriv F x) (deriv (deriv F) x) := by
  intro a F
  have db := hb.differentiable (by decide)
  have da := hb.differentiable_deriv_two
  filter_upwards [hD] with x hx
  have D₁ := (derivative_exp_weight_mul (s:=1) (db x).hasDerivAt (hY x).hasDerivAt).deriv
  have D₂ := (derivative2_exp_weight_mul 1 x db hY (da x) hx).deriv
  simp only [one_mul,one_pow] at D₁ D₂
  change deriv F x=Real.exp (b x)*(deriv Y x+deriv b x*Y x) at D₁
  rw [linearizedHeightWeakJetDensity,D₁,D₂]
  have ex : Real.exp (-2*b x)*(Real.exp (b x))^2=1 := by
    rw [sq,←mul_assoc,←Real.exp_add,←Real.exp_add,show -2*b x+b x+b x=0 by ring,Real.exp_zero]
  dsimp only [F,a]
  linear_combination (-(deriv (deriv Y) x+(deriv b x)^2*Y x)^2+
    (2*deriv b x*deriv Y x+deriv (deriv b) x*Y x)^2+(deriv Y x)^2-
    (deriv b x*Y x)^2+m x*(Y x)^2)*(-1)*ex

end KS.Stability

