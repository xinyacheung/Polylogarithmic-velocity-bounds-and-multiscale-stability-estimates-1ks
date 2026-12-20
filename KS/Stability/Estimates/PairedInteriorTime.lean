import KS.Stability.Estimates.PairedTimeEndpoints
open Set Filter MeasureTheory
open scoped Topology
namespace KS.Stability
/-- Fixed-window version. Right continuity at the two sample times suffices,
so a canonical forward energy path may be used before its final time. -/
theorem difference_quotient_fixed_window (E : ℝ → ℝ) (hm : AEStronglyMeasurable E volume)
    (hI : ∀ a b,IntervalIntegrable E volume a b) (a b : ℝ)
    (ca : ContinuousWithinAt E (Ioi a) a) (cb : ContinuousWithinAt E (Ioi b) b) :
    Tendsto (fun h : ℝ => h⁻¹*(∫ r in a..b,E (r+h)-E r)) (𝓝[>] 0) (𝓝 (E b-E a)) := by
  let I := fun t : ℝ => ∫ r in (0:ℝ)..t,E r
  have der (t : ℝ) (ct : ContinuousWithinAt E (Ioi t) t) :
      HasDerivWithinAt I (E t) (Ici t) t := intervalIntegral.integral_hasDerivWithinAt_right
    (hI 0 t) hm.stronglyMeasurableAtFilter ct
  have inc (t : ℝ) (ct : ContinuousWithinAt E (Ioi t) t) :
      HasDerivWithinAt (fun h : ℝ => I (t+h)) (E t) (Ioi 0) 0 := by
    have B : HasDerivWithinAt (fun h : ℝ => t+h) 1 (Ioi 0) 0 :=
      ((hasDerivAt_id (0:ℝ)).const_add t).hasDerivWithinAt
    have D := (show HasDerivWithinAt I (E t) (Ici t) (t+0) from by simpa only [add_zero] using der t ct).comp
      0 B (fun r hr => show t ≤ t+r from le_add_of_nonneg_right (show 0<r from hr).le)
    simpa only [Function.comp_def,mul_one] using D
  have D := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0:ℝ) ∉ Ioi 0)).mp ((inc b cb).sub (inc a ca))
  refine D.congr (fun h => ?_)
  rw [slope_def_field]; simp only [Pi.sub_apply,add_zero,sub_zero]
  have hi (x y : ℝ) : ∫ r in x..y,E r=I y-I x :=
    (intervalIntegral.integral_interval_sub_left (hI ..) (hI ..)).symm
  have hc : IntervalIntegrable (fun r : ℝ => E (r+h)) volume a b :=
    (IntervalIntegrable.comp_add_right_iff (by finiteness)).mpr (hI ..)
  rw [intervalIntegral.integral_sub (f := fun r => E (r+h)) (g := E) hc (hI a b),intervalIntegral.integral_comp_add_right,hi,hi]
  ring
end KS.Stability