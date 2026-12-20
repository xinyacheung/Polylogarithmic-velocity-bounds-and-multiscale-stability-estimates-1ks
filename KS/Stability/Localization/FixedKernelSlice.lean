import KS.Stability.Localization.LateBoxMasses
open Set MeasureTheory Filter
namespace KS.Stability
/-- Uniform fixed-kernel time budget for the compactness argument. The
spatial test derivatives have a fixed bound; both PDE coefficients may
vanish. Only a genuine square-mass bound enters the constant. -/
theorem local_fixed_kernel_slice (u k₁ k₂ k₄ : ℝ → ℝ) (ν η D M : ℝ)
    (cn : |ν|≤1) (ce : |η|≤1) (pd : 0≤D)
    (I : IntervalIntegrable (fun y => (u y)^2) volume (-1) 1)
    (cb : ∀ y∈Icc (-1:ℝ) 1, |k₁ y|≤D ∧ |k₂ y|≤D ∧ |k₄ y|≤D)
    (mass : (∫ y in (-1:ℝ)..1,(u y)^2)≤M) :
    |∫ y in (-1:ℝ)..1,-(ν*k₄ y+η*k₂ y)*u y+k₁ y*(u y)^2/2|≤3*D*(2+M) := by
  let f := fun y => -(ν*k₄ y+η*k₂ y)*u y+k₁ y*(u y)^2/2
  have ab : (-1:ℝ)≤1 := by norm_num
  have dom (y : ℝ) (hy : y∈Icc (-1:ℝ) 1) : |f y|≤3*D*(1+(u y)^2) := by
    obtain ⟨k1,k2,k4⟩ := cb y hy
    have B : |ν*k₄ y+η*k₂ y|≤2*D := by
      have X := mul_le_mul cn k4 (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
      have Y := mul_le_mul ce k2 (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
      calc _ ≤ |ν*k₄ y|+|η*k₂ y| := abs_add_le ..
           _ ≤ _ := by simp only [abs_mul]; linarith
    have ux : |u y|≤1+(u y)^2 := by nlinarith only [sq_nonneg (|u y|-1),sq_abs (u y),sq_nonneg (u y)]
    have X := mul_le_mul B ux (abs_nonneg _) (by positivity)
    have Y := mul_le_mul_of_nonneg_right k1 (sq_nonneg (u y))
    dsimp only [f]
    calc _≤|-(ν*k₄ y+η*k₂ y)*u y|+|k₁ y*(u y)^2/2| := abs_add_le ..
         _≤_ := by simp only [abs_mul,abs_neg,abs_div,abs_of_nonneg (sq_nonneg (u y)),abs_of_pos (by norm_num : (0:ℝ)<2)]
                   nlinarith only [X,Y,pd,mul_nonneg pd (sq_nonneg (u y))]
  have J : IntervalIntegrable (fun y => 1+(u y)^2) volume (-1) 1 := intervalIntegrable_const.add I
  have calcI : (∫ y in (-1:ℝ)..1,3*D*(1+(u y)^2))≤3*D*(2+M) := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add intervalIntegrable_const I,intervalIntegral.integral_const,smul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [mass]
  exact ((intervalIntegral.abs_integral_le_integral_abs ab).trans (by
    rw [intervalIntegral.integral_of_le ab,intervalIntegral.integral_of_le ab]
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) ((intervalIntegrable_iff_integrableOn_Ioc_of_le ab).mp (J.const_mul _))
    exact (ae_restrict_mem measurableSet_Ioc).mono (fun y hy => dom y ⟨hy.1.le,hy.2⟩))).trans calcI

end KS.Stability

