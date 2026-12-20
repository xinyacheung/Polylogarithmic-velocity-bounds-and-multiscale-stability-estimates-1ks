import KS.Stability.DeepWings.ActualShapeNormalForm
open Set MeasureTheory SchwartzMap
open scoped ContDiff
namespace KS.Stability

/-- The actual localized shape can be tested by the certified wave
quadratic form without differentiating at the edge of its inner core.
The fourth-order cutoff correction and both physical second-order
contributions are taken on the complete spatial interval. -/
theorem actual_deep_wing_shape_reference_form (ψ v S : ℝ → ℝ)
    (Q : ContDiff ℝ 4 ψ) (V : ContDiff ℝ 3 v) (Sc : ContDiff ℝ 1 S)
    (a b : ℝ) (ends : ∀ x∈({a,b} : Set ℝ),∀ j<4,iteratedDeriv j ψ x=0) :
    let χ := ψ*ψ
    let F := ψ*v
    let cut := fun x => 6*(deriv ψ x)^2*(deriv v x)^2-
      ((deriv ψ x)^2+4*deriv ψ x*iteratedDeriv 3 ψ x+3*(iteratedDeriv 2 ψ x)^2)*(v x)^2
    let core := fun x => -(iteratedDeriv 2 F x)^2-deriv S x*(F x)^2/2
    (∫ x in a..b,-χ x*(iteratedDeriv 2 v x)^2+
      (χ x+2*iteratedDeriv 2 χ x)*(deriv v x)^2-
      (χ x*deriv S x+iteratedDeriv 4 χ x+iteratedDeriv 2 χ x)*(v x)^2/2) =
    ∫ x in a..b,core x+(deriv F x)^2+cut x := by
  intro χ F cut core
  let L : ℝ → ℝ := fun x => -χ x*(iteratedDeriv 2 v x)^2+
      (χ x+2*iteratedDeriv 2 χ x)*(deriv v x)^2-
      (iteratedDeriv 4 χ x+iteratedDeriv 2 χ x)*(v x)^2/2
  let R : ℝ → ℝ := fun x => -(iteratedDeriv 2 F x)^2+(deriv F x)^2+cut x
  let P : ℝ → ℝ := fun x => deriv S x*(F x)^2/2
  have main : (∫ x in a..b,L x)=∫ x in a..b,R x := by
    refine (actual_deep_wing_shape_normal_form ψ v Q V a b ends).trans ?_
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only [R,cut]
    ring
  have χc : ContDiff ℝ 4 χ := Q.mul Q
  have Fc : ContDiff ℝ 3 F := (Q.of_le (by norm_num)).mul V
  have cχ := χc.continuous
  have cχ₂ := χc.continuous_iteratedDeriv (m:=2) (by norm_num)
  have cχ₄ := χc.continuous_iteratedDeriv (m:=4) (by norm_num)
  have cv := V.continuous
  have cv₁ := V.continuous_deriv (by norm_num)
  have cv₂ := V.continuous_iteratedDeriv (m:=2) (by norm_num)
  have cF := Fc.continuous
  have cF₁ := Fc.continuous_deriv (by norm_num)
  have cF₂ := Fc.continuous_iteratedDeriv (m:=2) (by norm_num)
  have cψ₁ := Q.continuous_deriv (by norm_num)
  have cψ₂ := Q.continuous_iteratedDeriv (m:=2) (by norm_num)
  have cψ₃ := Q.continuous_iteratedDeriv (m:=3) (by norm_num)
  have cS := Sc.continuous_deriv (by norm_num)
  have cL : Continuous L := by dsimp only [L]; fun_prop
  have cR : Continuous R := by dsimp only [R,cut]; fun_prop
  have cP : Continuous P := by dsimp only [P]; fun_prop
  calc
    _ = ∫ x in a..b,L x-P x := by
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only [L,P,χ,F,Pi.mul_apply]
      ring
    _ = ∫ x in a..b,R x-P x := by
      rw [intervalIntegral.integral_sub (cL.intervalIntegrable a b) (cP.intervalIntegrable a b),
        intervalIntegral.integral_sub (cR.intervalIntegrable a b) (cP.intervalIntegrable a b),main]
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only [R,core,P]
      ring

end KS.Stability
