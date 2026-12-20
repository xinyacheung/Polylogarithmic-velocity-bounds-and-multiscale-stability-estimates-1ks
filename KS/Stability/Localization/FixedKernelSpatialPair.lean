import KS.Stability.Localization.FixedKernelSlice
open Set MeasureTheory Filter
namespace KS.Stability
/-- Uniform amplitude and spatial variation share the same local mass
budget, since the averaging kernel is integrated on a fixed physical box. -/
theorem local_fixed_kernel_spatial_pair (u f g : ℝ → ℝ) (D M : ℝ)
    (hu : ContinuousOn u (Icc (-1:ℝ) 1)) (hf : Continuous f) (hg : Continuous g) (hd : 0≤D)
    (bound : ∀ y∈Icc (-1:ℝ) 1, |f y-g y|≤D) (mass : (∫ y in (-1:ℝ)..1,(u y)^2)≤M) :
    |(∫ y in (-1:ℝ)..1,f y*u y)-(∫ y in (-1:ℝ)..1,g y*u y)|≤D*(2+M) := by
  have ab : (-1:ℝ)≤1 := by norm_num
  have fi : IntervalIntegrable (fun y => f y*u y) volume (-1) 1 := (hf.continuousOn.mul hu).intervalIntegrable_of_Icc ab
  have gi : IntervalIntegrable (fun y => g y*u y) volume (-1) 1 := (hg.continuousOn.mul hu).intervalIntegrable_of_Icc ab
  have si : IntervalIntegrable (fun y => (u y)^2) volume (-1) 1 := (hu.pow 2).intervalIntegrable_of_Icc ab
  have j : IntervalIntegrable (fun y => 1+(u y)^2) volume (-1) 1 := intervalIntegrable_const.add si
  have P (y : ℝ) (hy : y∈Icc (-1:ℝ) 1) : |f y*u y-g y*u y|≤D*(1+(u y)^2) := by
    rw [←sub_mul,abs_mul]
    have H (x : ℝ) : |x|≤1+x^2 := by nlinarith only [sq_nonneg (|x|-1),sq_abs x,sq_nonneg x]
    exact mul_le_mul (bound y hy) (H _) (abs_nonneg _) hd
  rw [←intervalIntegral.integral_sub fi gi]
  have pay := intervalIntegral.norm_integral_le_of_norm_le (f:=fun y => f y*u y-g y*u y)
    (g:=fun y => D*(1+(u y)^2)) ab (by
      apply Eventually.of_forall; intro y hy
      exact P y ⟨hy.1.le,hy.2⟩) (j.const_mul D)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add intervalIntegrable_const si,intervalIntegral.integral_const,smul_eq_mul] at pay
  exact pay.trans (mul_le_mul_of_nonneg_left (by linarith only [mass]) hd)
end KS.Stability


