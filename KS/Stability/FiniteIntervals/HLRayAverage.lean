import KS.Stability.FiniteIntervals.HLCompactKernel
import Mathlib.MeasureTheory.Integral.Prod
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- The transformed true residual is integrated over the rectangle only
once. Both endpoint desmoothing errors may be included in the scalar A. -/
theorem ray_average {a b d A C : ℝ} (hab : a≤b) (e : ℝ → ℝ → ℝ)
    (ce : ContinuousOn (Function.uncurry e) (Icc a b ×ˢ Icc (-1:ℝ) 1))
    (ray : ∀ z∈Icc (-1:ℝ) 1,d≤A+∫ t in a..b,e t z)
    (slice : ∀ t∈Icc a b,(∫ z in (-1:ℝ)..1,rayKernel z*e t z)≤C) :
    d≤A+(b-a)*C := by
  let G := fun z : ℝ × ℝ => rayKernel z.2*e z.1 z.2
  have H : Continuous rayKernel := by unfold rayKernel; fun_prop
  have hG : ContinuousOn G (Icc a b ×ˢ Icc (-1:ℝ) 1) := (H.comp continuous_snd).continuousOn.mul ce
  have iG : Integrable G ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc (-1:ℝ) 1))) := by
    rw [Measure.prod_restrict,←Measure.volume_eq_prod]
    exact (hG.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hz : (-1:ℝ)≤1 := by norm_num
  have L : IntervalIntegrable (fun z => ∫ t in a..b,G (t,z)) volume (-1) 1 := by
    simp only [intervalIntegrable_iff_integrableOn_Ioc_of_le hz,intervalIntegral.integral_of_le hab]
    exact iG.integral_prod_right
  have R : IntervalIntegrable (fun t => ∫ z in (-1:ℝ)..1,G (t,z)) volume a b := by
    simp only [intervalIntegrable_iff_integrableOn_Ioc_of_le hab,intervalIntegral.integral_of_le hz]
    exact iG.integral_prod_left
  have swap : (∫ t in a..b,∫ z in (-1:ℝ)..1,G (t,z))=∫ z in (-1:ℝ)..1,∫ t in a..b,G (t,z) := by
    simp only [intervalIntegral.integral_of_le hz,intervalIntegral.integral_of_le hab]
    exact integral_integral_swap iG
  have left := intervalIntegral.integral_mono_on hz ((H.mul continuous_const).intervalIntegrable ..)
    L (f := fun z => rayKernel z*(d-A)) (fun z h => by
      dsimp only [G]; rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (by linarith only [ray z h]) (ray_kernel_pos h))
  have right := intervalIntegral.integral_mono_on hab R intervalIntegrable_const (g := fun _ => C) slice
  rw [intervalIntegral.integral_mul_const,ray_kernel_mass,one_mul,←swap] at left
  rw [intervalIntegral.integral_const,smul_eq_mul] at right
  linarith only [left,right]
end KS.Stability