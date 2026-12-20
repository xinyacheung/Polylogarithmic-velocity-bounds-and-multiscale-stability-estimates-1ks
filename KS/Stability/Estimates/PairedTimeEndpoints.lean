import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Ring
open Set Filter MeasureTheory
open scoped Topology
namespace KS.Stability
/-- Opposite endpoint averages recover the actual terminal minus initial
pairing. The integral only uses values on [a,b] whenever 0<h<b-a. -/
theorem difference_quotient_endpoints (E : ℝ → ℝ) (hm : AEStronglyMeasurable E volume) (hI : ∀ a b,IntervalIntegrable E volume a b) (a b : ℝ)
    (ca : ContinuousAt E a) (cb : ContinuousAt E b) :
    Tendsto (fun h : ℝ => h⁻¹*(∫ r in a..(b-h),E (r+h)-E r)) (𝓝[≠] 0) (𝓝 (E b-E a)) := by
  let I := fun t : ℝ => ∫ r in (0:ℝ)..t,E r
  have der (t : ℝ) (ct : ContinuousAt E t) : HasDerivAt I (E t) t :=
    intervalIntegral.integral_hasDerivAt_right (hI 0 t)
      hm.stronglyMeasurableAtFilter ct
  have db : HasDerivAt (fun h : ℝ => I b-I (b-h)) (E b) 0 := by
    have B : HasDerivAt (fun h : ℝ => b-h) (-1) 0 := by
      simpa only [zero_sub,Pi.sub_def,id_eq] using ((hasDerivAt_const (0:ℝ) b).sub (hasDerivAt_id (0:ℝ)))
    have D := (hasDerivAt_const (0:ℝ) (I b)).sub ((der (b-0) (by rwa [sub_zero])).comp 0 B)
    simpa only [Function.comp_def,Pi.sub_def,sub_zero,mul_neg_one,zero_sub,neg_neg] using D
  have da : HasDerivAt (fun h : ℝ => I (a+h)-I a) (E a) 0 := by
    have D := ((der (a+0) (by rwa [add_zero])).comp 0 ((hasDerivAt_id (0:ℝ)).const_add a)).sub_const (I a)
    simpa only [Function.comp_def,id_eq,add_zero,mul_one] using D
  have D := hasDerivAt_iff_tendsto_slope.mp (db.sub da)
  apply D.congr
  intro h
  rw [slope_def_field]
  simp only [Pi.sub_apply,sub_zero,add_zero,sub_self]
  have hi (x y : ℝ) : ∫ r in x..y,E r=I y-I x :=
    (intervalIntegral.integral_interval_sub_left (hI ..) (hI ..)).symm
  have hc' : IntervalIntegrable (fun r : ℝ => E (r+h)) volume a (b-h) := (IntervalIntegrable.comp_add_right_iff (by finiteness)).mpr (hI ..)
  rw [intervalIntegral.integral_sub (f := fun r => E (r+h)) (g := E) hc'
    (hI ..),intervalIntegral.integral_comp_add_right]
  rw [hi,hi,sub_add_cancel]
  ring
end KS.Stability