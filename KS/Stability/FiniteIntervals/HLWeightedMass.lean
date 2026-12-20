import KS.Stability.FiniteIntervals.HLRayAverage
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability
private theorem weighted_fubini {f : ℝ → ℝ → ℝ}
    (cf : ContinuousOn (Function.uncurry f) (Icc (0:ℝ) 2 ×ˢ Icc (-1:ℝ) 1)) :
    let F := fun t z => rayKernel z*f t z
    IntervalIntegrable (fun z => ∫ t in (0:ℝ)..2,F t z) volume (-1) 1 ∧
    IntervalIntegrable (fun t => ∫ z in (-1:ℝ)..1,F t z) volume 0 2 ∧
    (∫ t in (0:ℝ)..2,∫ z in (-1:ℝ)..1,F t z)=∫ z in (-1:ℝ)..1,∫ t in (0:ℝ)..2,F t z := by
  intro F
  have K : Continuous rayKernel := by unfold rayKernel; fun_prop
  have C : ContinuousOn (Function.uncurry F) (Icc (0:ℝ) 2 ×ˢ Icc (-1:ℝ) 1) :=
    (K.comp continuous_snd).continuousOn.mul cf
  have I : Integrable (Function.uncurry F) ((volume.restrict (Ioc (0:ℝ) 2)).prod (volume.restrict (Ioc (-1:ℝ) 1))) := by
    rw [Measure.prod_restrict,←Measure.volume_eq_prod]
    exact (C.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have Z : (-1:ℝ)≤1 := by norm_num
  have T : (0:ℝ)≤2 := by norm_num
  simp only [intervalIntegrable_iff_integrableOn_Ioc_of_le Z,intervalIntegrable_iff_integrableOn_Ioc_of_le T,
      intervalIntegral.integral_of_le T,intervalIntegral.integral_of_le Z]
  exact ⟨I.integral_prod_right,I.integral_prod_left,integral_integral_swap I⟩

/-- Average the ray mass and signed residual against the same finite
kernel; the linear price is imposed only after spatial integration by parts. -/
theorem finite_HL_weighted_mass {m e : ℝ → ℝ → ℝ} {D C : ℝ}
    (cm : ContinuousOn (Function.uncurry m) (Icc (0:ℝ) 2 ×ˢ Icc (-1:ℝ) 1))
    (ce : ContinuousOn (Function.uncurry e) (Icc (0:ℝ) 2 ×ˢ Icc (-1:ℝ) 1))
    (ray : ∀ z∈Icc (-1:ℝ) 1,(∫ t in (0:ℝ)..2,m t z)≤D+∫ t in (0:ℝ)..2,e t z)
    (price : ∀ t∈Icc (0:ℝ) 2,(∫ z in (-1:ℝ)..1,rayKernel z*e t z)≤C) :
    (∫ t in (0:ℝ)..2,∫ z in (-1:ℝ)..1,rayKernel z*m t z)≤D+2*C := by
  obtain ⟨Ml,_,Ms⟩ := weighted_fubini cm
  obtain ⟨El,Er,Es⟩ := weighted_fubini ce
  have K : Continuous rayKernel := by unfold rayKernel; fun_prop
  have p := intervalIntegral.integral_mono_on (by norm_num : (-1:ℝ)≤1) Ml
    (((K.mul continuous_const).intervalIntegrable ..).add El) (fun z hz => by
      dsimp only
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (ray z hz) (ray_kernel_pos hz)).trans_eq (mul_add ..))
  rw [intervalIntegral.integral_add ((K.mul continuous_const).intervalIntegrable ..) El] at p
  simp only [Pi.mul_apply] at p
  rw [intervalIntegral.integral_mul_const,ray_kernel_mass,one_mul,←Ms,←Es] at p
  have H := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤2) Er intervalIntegrable_const
    (g:=fun _ => C) price
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at H
  exact p.trans (add_le_add_right H _)
end KS.Stability
