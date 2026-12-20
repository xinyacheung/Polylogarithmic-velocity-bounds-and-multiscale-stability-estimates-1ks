import KS.Stability.FiniteIntervals.ProtectedHLContactLift
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Exact spacetime tangent remainder of the backward parabola, including
the barrier increment. Its quadratic error is along the actual ray. -/
theorem finite_HL_tangent_remainder (C b x t y s z : ℝ) (I : ℝ → ℝ)
    (ht : t<b) (hs : s<b) :
    let m := -(y-x)/(b-t)
    finiteProtectedHLParabola C b x I s z-
      finiteProtectedHLParabola C b x I t y =
      -(m^2/2)*(s-t)+m*(z-y)-((z-y)-m*(s-t))^2/(2*(b-s))-(I s-I t) := by
  dsimp only [finiteProtectedHLParabola]
  field_simp [sub_ne_zero.mpr ht.ne',sub_ne_zero.mpr hs.ne']; ring
end KS.Stability
