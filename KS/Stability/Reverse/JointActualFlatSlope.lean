import KS.Stability.Reverse.JointCoreDistanceTraces
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import KS.Stability.Reverse.JointOddAffineCoefficient
open Set MeasureTheory
namespace KS.Stability

/-- Recover the first derivative of the actual normalized shape discrepancy
from its own flat-region curvature and the two endpoint heights. -/
theorem reverse_joint_actual_flat_slope (f : ℝ → ℝ) (cf : ContDiff ℝ 2 f)
    {l u A : ℝ} (lu : l<u) (al : |f l|≤A) (au : |f u|≤A) :
    ∀ x∈Icc l u,(deriv f x)^2 ≤ 8*(A/(u-l))^2+
      2*(u-l)*(∫ z in l..u,(deriv (deriv f) z)^2) := by
  obtain ⟨v,hv,slope⟩ := exists_deriv_eq_slope f lu cf.continuous.continuousOn
    ((cf.differentiable (by decide)).differentiableOn)
  have f1 : ContDiff ℝ 1 f := cf.of_le (by decide)
  have d1 : ContDiff ℝ 1 (deriv f) := cf.deriv'
  have d2 : ContDiff ℝ 0 (deriv (deriv f)) := d1.deriv'
  have i2 := d2.continuous.pow 2
  have bounds := reference_core_free_trace f (show v∈Icc l u from ⟨hv.1.le,hv.2.le⟩)
    f1.contDiffOn.absolutelyContinuousOnInterval d1.contDiffOn.absolutelyContinuousOnInterval
    (i2.intervalIntegrable l u)
  have mass := (abs_sub _ _).trans (add_le_add au al)
  have diff : |(f u-f l)/(u-l)|≤2*(A/(u-l)) := by
    rw [abs_div,abs_of_pos (sub_pos.mpr lu)]
    calc
      _ ≤ (A+A)/(u-l) := div_le_div_of_nonneg_right mass (sub_nonneg.mpr lu.le)
      _ = _ := by ring
  have sq := pow_le_pow_left₀ (abs_nonneg _) diff 2
  rw [sq_abs] at sq
  intro x hx
  have h := (bounds x hx).1
  rw [slope] at h
  nlinarith only [h,sq]
end KS.Stability



