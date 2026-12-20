import KS.Stability.FiniteIntervals.HLCompactKernel
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability
/-- Uniform mass on the central physical width, tested by a kernel whose
support extends to four times that width and stays in the old rectangle. -/
theorem finite_HL_kernel_core (F : ℝ → ℝ) (cf : Continuous F)
    (pos : ∀ y∈Icc (-4:ℝ) 4,0≤F y) :
    (∫ y in (-1:ℝ)..1,F y)≤8*∫ z in (-1:ℝ)..1,rayKernel z*F (4*z) := by
  let G := fun z : ℝ => rayKernel z*F (4*z)
  have K : Continuous rayKernel := by unfold rayKernel; fun_prop
  have P : Continuous (fun z : ℝ => F (4*z)) := cf.comp (by fun_prop)
  have C : Continuous G := K.mul P
  have k (z : ℝ) (hz : z∈Icc (-(1/4):ℝ) (1/4)) : 1/2≤rayKernel z := by
    have H := mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr hz.1)
    have zl : (7/8:ℝ)≤1-z^2 := by nlinarith only [H]
    have w := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤7/8) zl 3
    unfold rayKernel
    nlinarith only [w]
  have low := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (-(1/4):ℝ)≤1/4)
    (P.intervalIntegrable ..) (((continuous_const (y:=(2:ℝ))).mul C).intervalIntegrable ..) (g:=fun z => 2*G z)
    (fun z hz => by
      have pn := pos (4*z) ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
      dsimp [G]; nlinarith only [mul_le_mul_of_nonneg_right (k z hz) pn])
  have grow := intervalIntegral.integral_mono_interval (f:=G) (by norm_num : (-1:ℝ)≤ -(1/4))
    (by norm_num : (-(1/4):ℝ)≤1/4) (by norm_num : (1/4:ℝ)≤1)
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall (fun z hz =>
      mul_nonneg (ray_kernel_pos ⟨hz.1.le,hz.2⟩) (pos (4*z) ⟨by linarith only [hz.1],by linarith only [hz.2]⟩)))) (C.intervalIntegrable (μ:=volume) ..)
  rw [intervalIntegral.integral_comp_mul_left F (by norm_num : (4:ℝ)≠0),intervalIntegral.integral_const_mul] at low
  norm_num only [smul_eq_mul,show (4:ℝ)* -(1/4)= -1 by norm_num,show (4:ℝ)*(1/4)=1 by norm_num] at low
  change _≤8*∫ z in (-1:ℝ)..1,G z
  linarith only [low,grow]
end KS.Stability
