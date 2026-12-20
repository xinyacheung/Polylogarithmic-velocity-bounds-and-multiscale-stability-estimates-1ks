import KS.Stability.DeepWings.ActualShapeResidualPayment

open Set MeasureTheory SchwartzMap
open scoped ContDiff
namespace KS.Stability

/-- Only the linear cutoff costs in the actual background shape balance.
The transport shell, parameter variation, and normalized-profile defect
remain available to be paid by their separate true sources. -/
theorem actual_deep_wing_linear_shape_cost (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) {t l r M J : ℝ} (tp : 0<t) (lr : l≤r)
    (ψ S : ℝ→ℝ) (ψc : ContDiff ℝ 4 ψ) (Sc : ContDiff ℝ 4 S)
    (bound : ∀ x∈Icc l r, |physicalKSHeightSlope φ hφ t x-S x|≤M ∧
      |deriv (fun y=>physicalKSHeightSlope φ hφ t y-S y) x|≤J) :
    let V := fun x=>physicalKSHeightSlope φ hφ t x-S x
    let Cut := fun x=>6*(deriv ψ x)^2*(deriv V x)^2-
      ((deriv ψ x)^2+4*deriv ψ x*iteratedDeriv 3 ψ x+3*(iteratedDeriv 2 ψ x)^2)*(V x)^2
    (∫ x in l..r,(deriv (ψ*V) x)^2+Cut x)≤
      2*J^2*(∫ x in l..r,(ψ x)^2)+(2*M^2+6*J^2)*(∫ x in l..r,(deriv ψ x)^2)+
        4*M^2*(∫ x in l..r,|deriv ψ x*iteratedDeriv 3 ψ x|) := by
  intro V Cut
  have Vc := (physicalKSHeightSlope_space_contDiff_four φ hφ tp).sub Sc
  have cψ := ψc.continuous_deriv (by decide)
  have cV := Vc.continuous_deriv (by decide)
  have c₂ := ψc.continuous_iteratedDeriv 2 (by decide)
  have c₃ := ψc.continuous_iteratedDeriv 3 (by decide)
  have cF := (ψc.mul Vc).continuous_deriv (by decide)
  have cc : Continuous Cut := by
    dsimp only [Cut]
    fun_prop
  let f₀ := fun x=>2*J^2*(ψ x)^2
  let f₁ := fun x=>(2*M^2+6*J^2)*(deriv ψ x)^2
  let f₂ := fun x=>4*M^2*|deriv ψ x * iteratedDeriv 3 ψ x|
  have f₀c : Continuous f₀ := (ψc.continuous.pow 2).const_mul _
  have f₁c : Continuous f₁ := (cψ.pow 2).const_mul _
  have f₂c : Continuous f₂ := (cψ.mul c₃).abs.const_mul _
  have P (x : ℝ) (hx : x∈Icc l r) :
      (deriv (ψ*V) x)^2+Cut x≤f₀ x+f₁ x+f₂ x := by
    have dd := (((ψc.differentiable (by decide) x).hasDerivAt).mul
      ((Vc.differentiable (by decide) x).hasDerivAt)).deriv
    have hV : (V x)^2≤M^2 := sq_le_sq.mpr ((bound x hx).1.trans (le_abs_self M))
    have hJ : (deriv V x)^2≤J^2 := sq_le_sq.mpr ((bound x hx).2.trans (le_abs_self J))
    have pu := mul_le_mul_of_nonneg_left hV (sq_nonneg (deriv ψ x))
    have ju := mul_le_mul_of_nonneg_left hJ (sq_nonneg (deriv ψ x))
    have jv := mul_le_mul_of_nonneg_left hJ (sq_nonneg (ψ x))
    have ab : -(deriv ψ x*iteratedDeriv 3 ψ x)≤|deriv ψ x*iteratedDeriv 3 ψ x| :=
      neg_le_abs _
    have a₁ := mul_le_mul_of_nonneg_right ab (sq_nonneg (V x))
    have a₂ := mul_le_mul_of_nonneg_left hV (abs_nonneg (deriv ψ x*iteratedDeriv 3 ψ x))
    have q₁ := sq_nonneg (deriv ψ x*V x-ψ x*deriv V x)
    have q₂ := mul_nonneg (sq_nonneg (deriv ψ x)) (sq_nonneg (V x))
    have q₃ := mul_nonneg (sq_nonneg (iteratedDeriv 2 ψ x)) (sq_nonneg (V x))
    change deriv (ψ*V) x=_ at dd
    rw [dd]
    dsimp only [Cut,f₀,f₁,f₂]
    nlinarith only [pu,ju,jv,a₁,a₂,q₁,q₂,q₃]
  calc
    _ ≤ ∫ x in l..r,f₀ x+f₁ x+f₂ x :=
      intervalIntegral.integral_mono_on lr (((cF.pow 2).add cc).intervalIntegrable l r)
        (((f₀c.add f₁c).add f₂c).intervalIntegrable l r) P
    _ = _ := by
      rw [intervalIntegral.integral_add (μ:=volume) (f:=fun x=>f₀ x+f₁ x) (g:=f₂)
        ((f₀c.add f₁c).intervalIntegrable l r) (f₂c.intervalIntegrable l r)]
      rw [intervalIntegral.integral_add (μ:=volume) (f:=f₀) (g:=f₁)
        (f₀c.intervalIntegrable l r) (f₁c.intervalIntegrable l r)]
      dsimp only [f₀,f₁,f₂]
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]

end KS.Stability
