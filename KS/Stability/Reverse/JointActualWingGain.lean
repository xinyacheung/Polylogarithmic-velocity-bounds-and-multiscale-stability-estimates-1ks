import KS.Stability.Reverse.JointActualWingPrimitive
open Set MeasureTheory
namespace KS.Stability

/-- On one real wing, a one-sided envelope contrast gives signed integrated
contrast for the true velocity. The only loss is the height gap times
the variation of the actual cutoff, including its endpoint traces. -/
theorem reverse_joint_actual_wing_gain (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) {t h a b D m A sign : ℝ} (ht : 0<t) (hh : 0<h)
    (ab : a≤b) (dp : 0≤D) (sg : |sign|≤1) (χ : ℝ→ℝ) (cw : ContDiff ℝ 1 χ)
    (nn : ∀ x∈Icc a b,0≤χ x) :
    let U := physicalKSHeightSlope φ hφ t
    let P := physicalKSEnvelopeSlope φ hφ h t
    let Δ := physicalKSHeightGap φ hφ h t
    (∀ x∈Icc a b, |Δ x|≤D) → (∀ x∈Icc a b,χ x≠0 → A≤sign*(m-P x)) →
    A*(∫ x in a..b,χ x)-D*(|χ a|+|χ b|+(∫ x in a..b, |deriv χ x|))≤
      sign*(∫ x in a..b,χ x*(m-U x)) := by
  intro U P Δ gap contrast
  have H := reverse_joint_actual_wing_primitive φ hφ ht hh ab dp χ cw gap
  obtain ⟨_,_,lip⟩ := physicalKSHeight_space_lipschitz_on φ hφ ht (le_refl t)
  obtain ⟨K,kU⟩ := physicalKSHeightSlope_lipschitz φ hφ ht
  have hp := (twoFootEnvelope_deriv_weak_spatial hh (lip t ⟨le_rfl,le_rfl⟩)
    (fun x => (physicalKSHeight_derivative_laws φ hφ ht x).1) kU).1
  have cp : Continuous P := hp.continuous
  have cu : Continuous U := kU.continuous
  have C₁ : Continuous (fun x => χ x*(m-P x)) := cw.continuous.mul (continuous_const.sub cp)
  have C₂ : Continuous (fun x => χ x*(U x-P x)) := cw.continuous.mul (cu.sub cp)
  have gain : A*(∫ x in a..b,χ x)≤sign*(∫ x in a..b,χ x*(m-P x)) := by
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on ab ((continuous_const.mul cw.continuous).intervalIntegrable _ _)
      ((continuous_const.mul C₁).intervalIntegrable _ _)
    intro x hx
    change A*χ x≤sign*(χ x*(m-P x))
    by_cases zero : χ x=0
    · simp [zero]
    · nlinarith only [mul_le_mul_of_nonneg_right (contrast x hx zero) (nn x hx)]
  have split (x : ℝ) : χ x*(m-U x)=χ x*(m-P x)-χ x*(U x-P x) := by ring
  simp_rw [split]
  rw [intervalIntegral.integral_sub (C₁.intervalIntegrable _ _) (C₂.intervalIntegrable _ _)]
  have paid := mul_le_mul_of_nonneg_right sg (abs_nonneg (∫ x in a..b,χ x*(U x-P x)))
  rw [←abs_mul,one_mul] at paid
  nlinarith only [gain,(le_abs_self _).trans (paid.trans H)]
end KS.Stability
