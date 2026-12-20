import KS.Stability.Estimates.PressureFlux
import KS.Stability.PhysicalSpace.FlankFourthSpatialDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
open Set Filter MeasureTheory SchwartzMap
open scoped ContDiff
namespace KS.Stability

/-- In a true positive-time physical wing, the complete linear height
flux pairs only with the first and third derivatives of the cutoff.
The cutoff and its first two derivatives vanish on the spatial walls. -/
theorem actual_deep_wing_linear_flux (φ : H1) (realφ : star (h1ToL2 φ)=h1ToL2 φ)
    {t c d : ℝ} (tp : 0<t) (_cd : c≤d) (ζ : ℝ → ℝ) (Z : ContDiff ℝ 3 ζ)
    (ends : ∀ x∈({c,d} : Set ℝ),ζ x=0 ∧ deriv ζ x=0 ∧ deriv (deriv ζ) x=0) :
    (∫ x in c..d,ζ x*physicalKSHeightLinearTerm φ realφ t x)=
      ∫ x in c..d,(deriv ζ x+deriv (deriv (deriv ζ)) x)*physicalKSHeightSlope φ realφ t x := by
  let U := physicalKSHeightSlope φ realφ t
  let U₁ := deriv U
  let U₂ := deriv U₁
  let U₃ := deriv U₂
  let Z₁ := deriv ζ
  let Z₂ := deriv Z₁
  let Z₃ := deriv Z₂
  have UC : ContDiff ℝ 4 U := physicalKSHeightSlope_space_contDiff_four φ realφ tp
  have UC₁ : ContDiff ℝ 3 U₁ := UC.deriv'
  have UC₂ : ContDiff ℝ 2 U₂ := UC₁.deriv'
  have UC₃ : ContDiff ℝ 1 U₃ := UC₂.deriv'
  have ZC₁ : ContDiff ℝ 2 Z₁ := Z.deriv'
  have ZC₂ : ContDiff ℝ 1 Z₂ := ZC₁.deriv'
  have ZC₃ : ContDiff ℝ 0 Z₃ := ZC₂.deriv'
  let R := fun x => ζ x*U₂ x-Z₁ x*U₁ x+(Z₂ x+ζ x)*U x
  have hD (x : ℝ) : HasDerivAt R ((ζ x*U₃ x+ζ x*U₁ x)+(Z₁ x+Z₃ x)*U x) x := by
    have dU : HasDerivAt U (U₁ x) x := (UC.differentiable (by norm_num) x).hasDerivAt
    have dU₁ : HasDerivAt U₁ (U₂ x) x := (UC₁.differentiable (by norm_num) x).hasDerivAt
    have dU₂ : HasDerivAt U₂ (U₃ x) x := (UC₂.differentiable (by norm_num) x).hasDerivAt
    have dZ : HasDerivAt ζ (Z₁ x) x := (Z.differentiable (by norm_num) x).hasDerivAt
    have dZ₁ : HasDerivAt Z₁ (Z₂ x) x := (ZC₁.differentiable (by norm_num) x).hasDerivAt
    have dZ₂ : HasDerivAt Z₂ (Z₃ x) x := (ZC₂.differentiable (by norm_num) x).hasDerivAt
    convert (((dZ.fun_mul dU₂).fun_sub (dZ₁.fun_mul dU₁)).fun_add ((dZ₂.fun_add dZ).fun_mul dU)) using 1
    ring
  have Rc (x : ℝ) (hx : x∈({c,d} : Set ℝ)) : R x=0 := by
    obtain ⟨e₀,e₁,e₂⟩ := ends x hx
    dsimp only [R,Z₁,Z₂]
    rw [e₀,e₁,e₂]
    ring
  have hc : Continuous (fun x => ζ x*U₃ x+ζ x*U₁ x) :=
    (Z.continuous.mul UC₃.continuous).add (Z.continuous.mul UC₁.continuous)
  have hc' : Continuous (fun x => (Z₁ x+Z₃ x)*U x) :=
    (ZC₁.continuous.add ZC₃.continuous).mul UC.continuous
  have value := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hD x) ((hc.add hc').intervalIntegrable c d)
  rw [Rc c (by simp),Rc d (by simp),sub_self,intervalIntegral.integral_add
    (hc.intervalIntegrable c d) (hc'.intervalIntegrable c d)] at value
  have err (x : ℝ) : physicalKSHeightLinearTerm φ realφ t x=-U₃ x-U₁ x :=
    (physical_linear_pressure φ realφ tp).2 x
  have eq : (∫ x in c..d,ζ x*physicalKSHeightLinearTerm φ realφ t x)=
      -(∫ x in c..d,(ζ x*U₃ x+ζ x*U₁ x)) := by
    rw [←intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x _
    change ζ x*physicalKSHeightLinearTerm φ realφ t x=-(ζ x*U₃ x+ζ x*U₁ x)
    rw [err]
    ring
  dsimp only [Z₃,Z₂,Z₁,U] at value
  rw [eq]
  linarith only [value]

end KS.Stability
