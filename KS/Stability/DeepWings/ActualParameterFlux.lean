import KS.Stability.DeepWings.ActualLinearShapeCost
import KS.Stability.DeepWings.ActualTwoWingShellBudget

open Set Filter MeasureTheory SchwartzMap
open scoped ContDiff
namespace KS.Stability

/-- Price the actual time differentiated template in the original
relative-energy identity at the frozen selected phase. -/
theorem actual_deep_wing_parameter_flux (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) {t l r m₁ a₁ C : ℝ} (tp : 0<t) (lr : l≤r)
    (ψ S B : ℝ→ℝ) (ψc : Continuous ψ) (Sc : Continuous S) (Bc : Continuous B)
    (bnd : ∀ x∈Icc l r,|B x|≤C) :
    let V := fun x=>physicalKSHeightSlope φ hφ t x-S x
    (∫ x in l..r, -(ψ x)^2*V x*(m₁+a₁*B x))≤
      (|m₁|+C*|a₁|)*(∫ x in l..r,(ψ x)^2*|V x|) := by
  intro V
  have vc := (physicalKSHeightSlope_space_contDiff_four φ hφ tp).continuous.sub Sc
  have fc : Continuous (fun x=> -(ψ x)^2*V x*(m₁+a₁*B x)) :=
    (((ψc.pow 2).neg.mul vc).mul (continuous_const.add (Bc.const_mul a₁)))
  have gc : Continuous (fun x=> (|m₁|+C*|a₁|)*((ψ x)^2*|V x|)) :=
    (((ψc.pow 2).mul vc.abs).const_mul (|m₁|+C*|a₁|))
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (μ:=volume) lr (fc.intervalIntegrable l r) (gc.intervalIntegrable l r)
  intro x hx
  have coef : |m₁+a₁*B x|≤|m₁|+C*|a₁| := by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,mul_comm C]
    linarith only [mul_le_mul_of_nonneg_left (bnd x hx) (abs_nonneg a₁)]
  calc
    _ ≤ |-(ψ x)^2*V x*(m₁+a₁*B x)| := le_abs_self _
    _ = |m₁+a₁*B x| * ((ψ x)^2*|V x|) := by
      rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg (ψ x))]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right coef (mul_nonneg (sq_nonneg _) (abs_nonneg _))

end KS.Stability
