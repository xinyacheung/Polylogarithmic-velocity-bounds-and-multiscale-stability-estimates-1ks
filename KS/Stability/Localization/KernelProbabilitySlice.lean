import KS.Stability.Localization.SmoothBandKernel
open Set MeasureTheory Filter
namespace KS.Stability
/-- The probability average supplied by Jensen is the identical spatial
test used in the true time-energy identity on the fixed physical box. -/
theorem local_kernel_probability_slice (k : ℝ → ℝ) (π : Measure ℝ) (r c : ℝ)
    (hr : 0<r) (small : 2*r<1/2) (hc : c∈Icc (-(1/2):ℝ) (1/2))
    (supp : Function.support k⊆Ioo r (2*r))
    (density : ∀ f : ℝ → ℝ,(∫ h,f h ∂π)=∫ h,k h*f h) (u : ℝ → ℝ) :
    (∫ h,u (c+h) ∂π)=∫ y in (-1:ℝ)..1,k (y-c)*u y := by
  rw [density,intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1)]
  have widen : (∫ h in Ioc ((-1:ℝ)-c) (1-c),k h*u (c+h))=∫ h,k h*u (c+h) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro h hh
    by_cases zero : k h=0
    · simp [zero]
    · have hloc := supp (show h∈Function.support k from zero)
      exact (hh ⟨by linarith only [hc.1,hr,hloc.1],by linarith only [hc.2,small,hloc.2]⟩).elim
  rw [←widen,←intervalIntegral.integral_of_le (by linarith : (-1:ℝ)-c≤1-c),
    ←intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1)]
  have jac := intervalIntegral.integral_comp_sub_right (fun h => k h*u (c+h)) (a:=(-1:ℝ)) (b:=1) c
  simpa only [add_sub_cancel] using jac.symm
end KS.Stability
