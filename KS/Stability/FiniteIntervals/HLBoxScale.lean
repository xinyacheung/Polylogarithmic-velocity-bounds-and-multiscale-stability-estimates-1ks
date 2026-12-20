import KS.Stability.FiniteIntervals.HLPhysicalRectangleMass
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability
/-- Exact ordinary interval Jacobians for a finite physical spacetime test. -/
theorem finite_HL_box_scale (f : ℝ → ℝ → ℝ) (s x T W a b l h c : ℝ)
    (ht : T≠0) (hw : W≠0) :
    (∫ t in a..b,∫ y in l..h,c*f (s+T*t) (x+W*y))=
      (c*W⁻¹*T⁻¹)*(∫ t in s+T*a..s+T*b,∫ y in x+W*l..x+W*h,f t y) := by
  let F := fun t => ∫ y in x+W*l..x+W*h,f t y
  have space (t : ℝ) : (∫ y in l..h,c*f (s+T*t) (x+W*y))=c*W⁻¹*F (s+T*t) := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_add_mul _ hw x,smul_eq_mul]
    dsimp [F]; ring
  simp only [space,intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_add_mul F ht s,smul_eq_mul]
  dsimp [F]; ring
end KS.Stability
