import KS.Stability.Localization.SquareVelocityMollification
open Set MeasureTheory Filter
namespace KS.Stability
/-- The fourth sum needed for squared-velocity smoothing costs only
the unshifted fourth mass and the already controlled increment. -/
theorem local_square_smoothing_fourth_budget {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (u v : Z → ℝ) (I A : ℝ)
    (ui : Integrable (fun z => (u z)^4) μ) (di : Integrable (fun z => (u z-v z)^4) μ)
    (si : Integrable (fun z => (u z+v z)^4) μ)
    (inc : (∫ z,(u z-v z)^4 ∂μ)≤I) (cap : (∫ z,(u z)^4 ∂μ)≤A) :
    (∫ z,(u z+v z)^4 ∂μ)≤128*A+8*I := by
  have P (x y : ℝ) : (x+y)^4≤8*(x^4+y^4) := by
    have q : (x+y)^2≤2*(x^2+y^2) := by nlinarith only [sq_nonneg (x-y)]
    have r := pow_le_pow_left₀ (sq_nonneg (x+y)) q 2
    nlinarith only [r,sq_nonneg (x^2-y^2)]
  have row (z : Z) : (u z+v z)^4≤128*(u z)^4+8*(u z-v z)^4 := by
    nlinarith only [P (2*u z) (v z-u z)]
  have R := integral_mono si ((ui.const_mul 128).add (di.const_mul 8)) row
  change (∫ z,(u z+v z)^4 ∂μ)≤∫ z,128*(u z)^4+8*(u z-v z)^4 ∂μ at R
  rw [integral_add (ui.const_mul 128) (di.const_mul 8),integral_const_mul,integral_const_mul] at R
  linarith only [R,inc,cap]
end KS.Stability