import KS.Stability.Clamped.GreenInverse
import KS.Stability.Clamped.ZeroExtension
open Set MeasureTheory
open scoped ContDiff
namespace KS.Stability

theorem primitive_square {f : ℝ → ℝ} (hf : Continuous f) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    (cellPrimitive f y)^2 ≤ ∫ x in (0:ℝ)..1,(f x)^2 := by
  let m := cellPrimitive f y
  have H := intervalIntegral.integral_nonneg_of_forall (μ := volume) hy.1 (fun x => sq_nonneg (f x-m))
  have eqn (x : ℝ) : (f x-m)^2=(f x)^2-(2*m)*f x+m^2 := by ring
  simp_rw [eqn] at H
  have hc : Continuous (fun x => (f x)^2-(2*m)*f x) := (hf.pow 2).sub (continuous_const.mul hf)
  rw [intervalIntegral.integral_add (f := fun x => (f x)^2-(2*m)*f x) (g := fun _ => m^2)
      (hc.intervalIntegrable ..) (continuous_const.intervalIntegrable ..),
    intervalIntegral.integral_sub (f := fun x => (f x)^2) (g := fun x => (2*m)*f x)
      ((hf.pow 2).intervalIntegrable ..) ((continuous_const.mul hf).intervalIntegrable ..),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at H
  change 0 ≤ (∫ x in (0:ℝ)..y,(f x)^2)-2*m*m+y*m^2 at H
  have H' : m^2 ≤ ∫ x in (0:ℝ)..y,(f x)^2 := by
    nlinarith only [H,mul_nonneg (sub_nonneg.mpr hy.2) (sq_nonneg m)]
  exact H'.trans (intervalIntegral.integral_mono_interval le_rfl hy.1 hy.2
    (.of_forall fun x => sq_nonneg _) ((hf.pow 2).intervalIntegrable ..))

theorem clamped_lower_jets (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (h0 : g 0=0) (hd0 : deriv g 0=0) :
    (∫ y in (0:ℝ)..1,(g y)^2) ≤ (∫ y in (0:ℝ)..1,(deriv g y)^2) ∧
    (∫ y in (0:ℝ)..1,(deriv g y)^2) ≤ ∫ y in (0:ℝ)..1,(iteratedDeriv 2 g y)^2 := by
  have H (F f : ℝ → ℝ) (hF : Continuous F) (hf : Continuous f) (h : ∀ y,HasDerivAt F (f y) y) (hz : F 0=0) :
      (∫ y in (0:ℝ)..1,(F y)^2) ≤ ∫ y in (0:ℝ)..1,(f y)^2 := by
    have he (y : ℝ) : cellPrimitive f y=F y := by
      simpa only [cellPrimitive,hz,sub_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := (0:ℝ)) (b := y) (fun u _ => h u) (hf.intervalIntegrable ..)
    have H := intervalIntegral.integral_mono_on (μ := volume) (a := (0:ℝ)) (b := 1) (by norm_num)
      ((hF.pow 2).intervalIntegrable ..) (g := fun _ => ∫ y in (0:ℝ)..1,(f y)^2)
      (continuous_const.intervalIntegrable ..) (fun y hy => by simpa only [he,Pi.pow_apply] using primitive_square hf hy)
    simpa using H
  refine ⟨H _ _ hg.continuous (hg.continuous_deriv (by decide)) (fun y => (hg.differentiable (by decide) y).hasDerivAt) h0,
    H _ _ (hg.continuous_deriv (by decide)) (hg.continuous_iteratedDeriv' 2) (fun y => ?_) hd0⟩
  simpa [iteratedDeriv_succ] using (hg.differentiable_deriv_two y).hasDerivAt

theorem green_pair (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    (∫ y in (0:ℝ)..1,iteratedDeriv 2 (cellGreen f) y*iteratedDeriv 2 (cellGreen g) y) =
      ∫ y in (0:ℝ)..1,cellGreen f y*g y := by
  obtain ⟨hF,f0,f1,df0,df1,_⟩ := clamped_green_inverse hf
  obtain ⟨hG,_,_,_,_,dg⟩ := clamped_green_inverse hg
  have hc : ContDiff ℝ 2 (iteratedDeriv 2 (cellGreen g)) :=
    by simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using (show ContDiff ℝ 2 (deriv (deriv (cellGreen g))) from hG.deriv'.deriv')
  have he : iteratedDeriv 2 (iteratedDeriv 2 (cellGreen g))=g := by
    exact Eq.trans (by simp only [iteratedDeriv_succ,iteratedDeriv_zero] : iteratedDeriv 2 (iteratedDeriv 2 (cellGreen g))=iteratedDeriv 4 (cellGreen g)) dg
  simpa only [he] using clamped_zero_extension_pair _ _ (hF.of_le (by decide)) hc f0 f1 df0 df1

end KS.Stability