import KS.Stability.DeepWings.ActualLinearShapeCost

open Set Filter MeasureTheory SchwartzMap
open scoped ContDiff
namespace KS.Stability

/-- Absorb the entire physical anti-diffusion term of the true relative
energy into any fixed part of the same curvature. Only its physical
square mass remains, even on the wider j=3/4 macro scale. -/
theorem actual_deep_wing_first_gradient_absorption (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) {t l r ε : ℝ} (tp : 0<t)
    (lr : l≤r) (ep : 0<ε) (ψ S : ℝ→ℝ)
    (cp : ContDiff ℝ 2 ψ) (cs : ContDiff ℝ 2 S) (el : ψ l=0) (er : ψ r=0) :
    let V := fun x=>physicalKSHeightSlope φ hφ t x-S x
    let F := ψ*V
    (∫ x in l..r,(deriv F x)^2)≤
      ε*(∫ x in l..r,(iteratedDeriv 2 F x)^2)+(4*ε)⁻¹*(∫ x in l..r,(F x)^2) := by
  intro V F
  have C : ContDiff ℝ 2 F := cp.mul (((physicalKSHeightSlope_space_contDiff_four φ hφ tp).of_le (by decide)).sub cs)
  have C₁ : ContDiff ℝ 1 (deriv F) := C.deriv'
  have f₁ : Continuous (deriv F) := C.continuous_deriv (by decide)
  have f₂ : Continuous (iteratedDeriv 2 F) := C.continuous_iteratedDeriv 2 (by decide)
  have d₂ : deriv (deriv F)=iteratedDeriv 2 F := by
    rw [iteratedDeriv_succ,iteratedDeriv_one]
  let P := fun x=>F x*deriv F x
  have hd (x : ℝ) : HasDerivAt P ((deriv F x)^2+F x*iteratedDeriv 2 F x) x := by
    have H := (((C.differentiable (by decide) x).hasDerivAt).fun_mul
      ((C₁.differentiable (by decide) x).hasDerivAt))
    rw [d₂] at H
    simpa only [P,pow_two,add_comm] using H
  have fin : (∫ x in l..r,(deriv F x)^2+F x*iteratedDeriv 2 F x)=0 := by
    have Q := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>hd x)
      (((f₁.pow 2).add (C.continuous.mul f₂)).intervalIntegrable l r)
    simpa [P,F,el,er,Pi.mul_apply] using Q
  rw [intervalIntegral.integral_add (f:=fun x=>(deriv F x)^2)
    (g:=fun x=>F x*iteratedDeriv 2 F x) ((f₁.pow 2).intervalIntegrable l r)
    ((C.continuous.mul f₂).intervalIntegrable l r)] at fin
  have pt (x : ℝ) (_ : x∈Icc l r) :
      -(F x*iteratedDeriv 2 F x)≤ε*(iteratedDeriv 2 F x)^2+(4*ε)⁻¹*(F x)^2 := by
    have A := sq_nonneg (2*ε*iteratedDeriv 2 F x+F x)
    apply le_of_mul_le_mul_right _ (show 0<4*ε by positivity)
    calc
      _ ≤ (ε*(iteratedDeriv 2 F x)^2)*(4*ε)+(F x)^2 := by nlinarith only [A]
      _ = _ := by field_simp [ep.ne']
  have Q := intervalIntegral.integral_mono_on (μ:=volume) lr
    ((C.continuous.mul f₂).neg.intervalIntegrable l r)
    ((((f₂.pow 2).const_mul ε).add ((C.continuous.pow 2).const_mul (4*ε)⁻¹)).intervalIntegrable l r) pt
  change (∫ x in l..r,-(F x*iteratedDeriv 2 F x))≤
    ∫ x in l..r,ε*(iteratedDeriv 2 F x)^2+(4*ε)⁻¹*(F x)^2 at Q
  rw [intervalIntegral.integral_neg,
    intervalIntegral.integral_add (μ:=volume) (f:=fun x=>ε*(iteratedDeriv 2 F x)^2)
      (g:=fun x=>(4*ε)⁻¹*(F x)^2) (((f₂.pow 2).const_mul ε).intervalIntegrable l r)
      (((C.continuous.pow 2).const_mul (4*ε)⁻¹).intervalIntegrable l r),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at Q
  linarith only [Q,fin]

end KS.Stability
