import KS.Stability.Reverse.JointLocalWingPrimitive
open Set MeasureTheory
namespace KS.Stability
/-- Local envelope gain from the signed height gap on the same subinterval. -/
theorem reverse_joint_local_wing_gain (U P Δ : ℝ→ℝ)
    {a b D m A sign : ℝ} (ab : a≤b) (sg : |sign|≤1) (χ : ℝ→ℝ) (cw : ContDiff ℝ 1 χ)
    (nn : ∀ x∈Icc a b,0≤χ x) (cu : ContinuousOn U (Icc a b)) (cp : ContinuousOn P (Icc a b))
    (du : ∀ x∈Icc a b,HasDerivAt Δ (U x-P x) x)
    (gap : ∀ x∈Icc a b,|Δ x|≤D)
    (contrast : ∀ x∈Icc a b,χ x≠0 → A≤sign*(m-P x)) :
    A*(∫ x in a..b,χ x)-D*(|χ a|+|χ b|+(∫ x in a..b,|deriv χ x|))≤
      sign*(∫ x in a..b,χ x*(m-U x)) := by
  have H := reverse_joint_local_wing_primitive U P Δ ab χ cw du (cu.sub cp) gap
  have C₁ : ContinuousOn (fun x => χ x*(m-P x)) (Icc a b) := cw.continuous.continuousOn.mul (continuousOn_const.sub cp)
  have C₂ : ContinuousOn (fun x => χ x*(U x-P x)) (Icc a b) := cw.continuous.continuousOn.mul (cu.sub cp)
  have gain : A*(∫ x in a..b,χ x)≤sign*(∫ x in a..b,χ x*(m-P x)) := by
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on ab ((continuous_const.mul cw.continuous).intervalIntegrable _ _)
      ((continuousOn_const.mul C₁).intervalIntegrable_of_Icc ab)
    intro x hx
    change A*χ x≤sign*(χ x*(m-P x))
    by_cases zero : χ x=0
    · simp [zero]
    · nlinarith only [mul_le_mul_of_nonneg_right (contrast x hx zero) (nn x hx)]
  have split (x : ℝ) : χ x*(m-U x)=χ x*(m-P x)-χ x*(U x-P x) := by ring
  simp_rw [split]
  rw [intervalIntegral.integral_sub (C₁.intervalIntegrable_of_Icc ab) (C₂.intervalIntegrable_of_Icc ab)]
  have paid := mul_le_mul_of_nonneg_right sg (abs_nonneg (∫ x in a..b,χ x*(U x-P x)))
  rw [←abs_mul,one_mul] at paid
  nlinarith only [gain,(le_abs_self _).trans (paid.trans H)]
end KS.Stability

