import KS.Stability.FiniteIntervals.HLTrueMeanCurrent
open Set MeasureTheory
namespace KS.Stability
/-- Uniform square and cubic mass on a unit space-time box when a true
field has small L⁴ error relative to a bounded late-time limit. -/
theorem local_late_box_masses (u w : ℝ × ℝ → ℝ) (M : ℝ)
    (hu : ContinuousOn u (Icc (-1:ℝ) 0 ×ˢ Icc (-1:ℝ) 1)) (_hM : 0≤M) :
    let μ := (volume.restrict (Ioc (-1:ℝ) 0)).prod (volume.restrict (Ioc (-1:ℝ) 1))
    (∀ᵐ z ∂μ,|w z|≤M) → Integrable (fun z => |u z-w z|^4) μ →
    (∫ z,|u z-w z|^4 ∂μ)≤1 →
    (∫ t in (-1:ℝ)..0,∫ y in (-1:ℝ)..1,(u (t,y))^2)+
      (∫ t in (-1:ℝ)..0,∫ y in (-1:ℝ)..1,|u (t,y)|^3)≤64*(1+M^4) := by
  intro μ bounds ie small
  have ab : (-1:ℝ)≤0 := by norm_num
  have lr : (-1:ℝ)≤1 := by norm_num
  obtain ⟨I₂,_,_,P₂⟩ := finite_HL_rectangle_integrals ab lr (Function.curry (fun z => (u z)^2)) (by apply (hu.pow (2 : ℕ)).congr; rintro ⟨t,y⟩ _; rfl)
  obtain ⟨I₃,_,_,P₃⟩ := finite_HL_rectangle_integrals ab lr (Function.curry (fun z => |u z|^3)) (by apply (hu.abs.pow (3 : ℕ)).congr; rintro ⟨t,y⟩ _; rfl)
  simp only [Function.curry_apply,Function.uncurry_curry,Prod.mk.eta] at I₂ I₃ P₂ P₃
  have pos (x : ℝ) : x^2+|x|^3≤2+2*x^4 := by
    rcases le_or_gt (abs x) 1 with h|h
    · have X := pow_le_pow_left₀ (abs_nonneg x) h 2
      have Y := pow_le_pow_left₀ (abs_nonneg x) h 3
      simp only [sq_abs,one_pow] at X Y; nlinarith only [X,Y,sq_nonneg (x^2)]
    · have X := pow_le_pow_right₀ h.le (show 2≤4 by decide)
      have Y := pow_le_pow_right₀ h.le (show 3≤4 by decide)
      rw [sq_abs,← abs_pow,abs_of_nonneg (by positivity)] at X
      rw [← abs_pow x 4,abs_of_nonneg (by positivity : 0≤x^4)] at Y; linarith
  have fourth (x y : ℝ) (hy : |y|≤M) : x^4≤8*(|x-y|^4+M^4) := by
    have H := (abs_sub _ _ : |x-(x-y)|≤|x|+|x-y|)
    have T : |x|≤|x-y|+M := by
      calc _ = |(x-y)+y| := by rw [sub_add_cancel]
           _ ≤ |x-y|+|y| := abs_add_le .. 
           _ ≤ _ := by linarith
    have Q := pow_le_pow_left₀ (abs_nonneg x) T 4
    have G : (|x-y|+M)^2≤2*(|x-y|^2+M^2) := by nlinarith only [sq_nonneg (|x-y|-M)]
    have V := pow_le_pow_left₀ (sq_nonneg _) G 2
    rw [← abs_pow,abs_of_nonneg (by positivity)] at Q
    nlinarith only [Q,V,sq_nonneg (|x-y|^2-M^2)]
  have total : μ.real Set.univ=2 := by
    dsimp only [μ,Measure.real]; rw [← univ_prod_univ,Measure.prod_prod,Measure.restrict_apply_univ,Measure.restrict_apply_univ,Real.volume_Ioc,Real.volume_Ioc]; norm_num
  have cost := integral_mono_ae (I₂.add I₃) (integrable_const (2+16*M^4) |>.add (ie.const_mul 16))
    (bounds.mono fun z hz => by
      change (u z)^2+|u z|^3≤2+16*M^4+16*|u z-w z|^4
      linarith only [pos (u z),fourth (u z) (w z) hz])
  change (∫ z,(u z)^2+|u z|^3 ∂μ)≤∫ z,(2+16*M^4)+16*|u z-w z|^4 ∂μ at cost
  rw [integral_add I₂ I₃,integral_add (integrable_const _) (ie.const_mul 16),integral_const_mul,integral_const,smul_eq_mul,total] at cost
  rw [←P₂,←P₃]; linarith only [cost,small,sq_nonneg (M^2)]

end KS.Stability
