import KS.Stability.Estimates.EnvelopeTransport
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
open Set MeasureTheory
namespace KS.Stability

/-- Weighted signed velocity error of a true one-sided wing against its
envelope. Both endpoint terms are retained at an arbitrary truncated phase. -/
theorem reverse_joint_actual_wing_primitive (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) {t h a b D : ℝ} (ht : 0<t) (hh : 0<h)
    (ab : a≤b) (_dp : 0≤D) (χ : ℝ→ℝ) (cw : ContDiff ℝ 1 χ) :
    let U := physicalKSHeightSlope φ hφ t
    let P := physicalKSEnvelopeSlope φ hφ h t
    let Δ := physicalKSHeightGap φ hφ h t
    (∀ x∈Icc a b, |Δ x|≤D) →
    |∫ x in a..b,χ x*(U x-P x)|≤D*(|χ a|+|χ b|+(∫ x in a..b, |deriv χ x|)) := by
  intro U P Δ gap
  obtain ⟨_,_,lip⟩ := physicalKSHeight_space_lipschitz_on φ hφ ht (le_refl t)
  obtain ⟨K,kU⟩ := physicalKSHeightSlope_lipschitz φ hφ ht
  have hp := (twoFootEnvelope_deriv_weak_spatial hh (lip t ⟨le_rfl,le_rfl⟩)
    (fun x => (physicalKSHeight_derivative_laws φ hφ ht x).1) kU).1
  have du (x : ℝ) : HasDerivAt Δ (U x-P x) x := (physicalKSHeightGap_slope_identities φ hφ hh ht x).1
  have cd : Continuous Δ := continuous_iff_continuousAt.mpr (fun x => (du x).continuousAt)
  have cp : Continuous (fun x => U x-P x) := kU.continuous.sub hp.continuous
  have dc : Continuous (deriv χ) := (show ContDiff ℝ 0 (deriv χ) from cw.deriv').continuous
  have ib := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a:=a) (b:=b) (fun x _ => (cw.differentiable (by decide) x).hasDerivAt) (fun x _ => du x)
    (dc.intervalIntegrable _ _) (cp.intervalIntegrable _ _)
  have last : |∫ x in a..b,deriv χ x*Δ x|≤(∫ x in a..b, |deriv χ x|)*D := by
    refine (intervalIntegral.abs_integral_le_integral_abs ab).trans ?_
    rw [←intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_mono_on ab ((dc.mul cd).abs.intervalIntegrable _ _)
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
