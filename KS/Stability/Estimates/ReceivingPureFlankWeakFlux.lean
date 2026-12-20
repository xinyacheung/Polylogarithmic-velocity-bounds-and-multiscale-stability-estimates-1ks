import KS.Stability.PhysicalSpace.FlankActualPureComparison
import KS.Stability.PhysicalSpace.ActualWeakJetMaterialSplit

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators

namespace KS.Stability

/-- The conservative potential of the pure side weight differs from the
true weak space-time form by a single full-cell flux. This identity
requires only the actual second spatial jet and the two value traces. -/
theorem receiving_pure_flank_pressure_flux (w w₁ w₂ wt u q a a₁ f f₁ f₂ b : ℝ)
    (hB : Real.exp (-2*b)=w) (h₁ : -2*a*w=w₁) (h₂ : (2*a₁-4*a^2)*w=-w₂)
    (m : ℝ) (hm : w*m=(q*w+u*w₁+wt)/2) :
    linearizedHeightWeakJetDensity b a a₁ m f f₁ f₂ =
      -f₂*(w*f₂+2*w₁*f₁+w₂*f)+f₁*(w*f₁+w₁*f)-u*w*f*f₁+wt*f^2/2+
        ((q*w+u*w₁)*f^2/2+u*w*f*f₁) := by
  rw [linearizedHeightWeakJetDensity,hB]
  calc
    _ = -f₂*(w*f₂+2*(-2*a*w)*f₁-((2*a₁-4*a^2)*w)*f)+
          f₁*(w*f₁+(-2*a*w)*f)+(w*m)*f^2 := by ring
    _ = _ := by rw [h₁,h₂,hm]; ring

/-- The extra conservative flux vanishes on the *whole* clamped
receiving cell. The identity says nothing about internal core traces. -/
theorem receiving_pure_flank_flux_integral
    (U w F : ℝ → ℝ) (l r : ℝ)
    (hU : ContDiff ℝ 1 U) (hw : ContDiff ℝ 1 w) (hF : ContDiff ℝ 1 F)
    (hl : F l=0) (hr : F r=0) :
    (∫ x in l..r,(deriv U x*w x+U x*deriv w x)*(F x)^2/2+
      U x*w x*F x*deriv F x)=0 := by
  let G := fun x => U x*w x*(F x)^2/2
  have H : ContDiff ℝ 1 G := ((hU.mul hw).mul (hF.pow 2)).div_const 2
  have d (x : ℝ) : HasDerivAt G
      ((deriv U x*w x+U x*deriv w x)*(F x)^2/2+U x*w x*F x*deriv F x) x := by
    have dU := (hU.differentiable (by decide) x).hasDerivAt
    have dw := (hw.differentiable (by decide) x).hasDerivAt
    have dF := (hF.differentiable (by decide) x).hasDerivAt
    convert ((dU.mul dw).mul (dF.fun_pow 2)).div_const 2 using 1
    simp only [Pi.mul_apply]
    ring
  have hi : IntervalIntegrable (deriv G) volume l r :=
    (contDiff_one_iff_deriv.mp H).2.intervalIntegrable l r
  have hEq : (fun x => (deriv U x*w x+U x*deriv w x)*(F x)^2/2+
      U x*w x*F x*deriv F x)=deriv G := funext (fun x => (d x).deriv.symm)
  rw [hEq,intervalIntegral.integral_deriv_eq_sub (fun x _ => (d x).differentiableAt) hi]
  simp [G,hl,hr]


end KS.Stability
