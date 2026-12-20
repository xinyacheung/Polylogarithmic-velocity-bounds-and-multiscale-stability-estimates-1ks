import KS.Stability.Reverse.JointActualWingPrimitive
open Set MeasureTheory
namespace KS.Stability
/-- Signed integration by parts on this finite receiver strip only. -/
theorem reverse_joint_local_wing_primitive (U P Δ : ℝ → ℝ)
    {a b D : ℝ} (ab : a≤b) (χ : ℝ→ℝ) (cw : ContDiff ℝ 1 χ)
    (du : ∀ x∈Icc a b, HasDerivAt Δ (U x-P x) x)
    (cp : ContinuousOn (fun x => U x-P x) (Icc a b))
    (gap : ∀ x∈Icc a b, |Δ x|≤D) :
    |∫ x in a..b,χ x*(U x-P x)|≤D*(|χ a|+|χ b|+(∫ x in a..b, |deriv χ x|)) := by
  have cd : ContinuousOn Δ (Icc a b) := fun x hx => (du x hx).continuousAt.continuousWithinAt
  have dc : Continuous (deriv χ) := (show ContDiff ℝ 0 (deriv χ) from cw.deriv').continuous
  have ib := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a:=a) (b:=b) (fun x _ => (cw.differentiable (by decide) x).hasDerivAt) (fun x hx => du x (uIcc_of_le ab ▸ hx))
    (dc.intervalIntegrable _ _) (cp.intervalIntegrable_of_Icc ab)
  have last : |∫ x in a..b,deriv χ x*Δ x|≤(∫ x in a..b, |deriv χ x|)*D := by
    refine (intervalIntegral.abs_integral_le_integral_abs ab).trans ?_
    rw [←intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_mono_on ab ((dc.continuousOn.mul cd).abs.intervalIntegrable_of_Icc ab)
      ((dc.abs.mul continuous_const).intervalIntegrable _ _)
    intro x hx
    change |deriv χ x*Δ x|≤|deriv χ x| *D
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (gap x hx) (abs_nonneg _)
  have ea := mul_le_mul_of_nonneg_left (gap a ⟨le_rfl,ab⟩) (abs_nonneg (χ a))
  have eb := mul_le_mul_of_nonneg_left (gap b ⟨ab,le_rfl⟩) (abs_nonneg (χ b))
  rw [ib]
  have sub := abs_sub (χ b*Δ b-χ a*Δ a) (∫ x in a..b,deriv χ x*Δ x)
  have ends := abs_sub (χ b*Δ b) (χ a*Δ a)
  rw [abs_mul,abs_mul] at ends
  nlinarith only [sub,ends,last,ea,eb]
end KS.Stability

