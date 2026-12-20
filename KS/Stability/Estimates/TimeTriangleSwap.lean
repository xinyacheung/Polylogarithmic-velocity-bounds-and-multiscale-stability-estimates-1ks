import KS.Stability.Clamped.FixedWeightEnergy
import Mathlib.MeasureTheory.Integral.Prod
open Set Filter MeasureTheory
namespace KS.Stability
/-- Moving spatial tests may be differentiated before taking the weak time
identity. The diagonal is negligible and no time derivative of the rough
solution is taken as an L² function. -/
theorem time_triangle_swap (a b : ℝ) (hab : a≤b) (K : ℝ → ℝ → ℝ)
    (hi : Integrable (Function.uncurry K) ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b)))) :
    (∫ r in a..b,∫ t in r..b,K r t) = ∫ t in a..b,∫ r in a..t,K r t := by
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  let J := {x : ℝ × ℝ | x.1<x.2}
  let H := J.indicator (Function.uncurry K)
  have hJ : MeasurableSet J := measurableSet_lt measurable_fst measurable_snd
  have hH : Integrable H (μ.prod μ) := hi.indicator hJ
  have hswap := integral_integral_swap (f := fun r t => H (r,t)) (μ := μ) (ν := μ) hH
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab]
  change (∫ r,∫ t in r..b,K r t ∂volume ∂μ)=(∫ t,∫ r in a..t,K r t ∂volume ∂μ)
  refine Eq.trans (integral_congr_ae ?_) (hswap.trans (integral_congr_ae ?_))
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))] with r hr
    have eq1 : (fun t => H (r,t))=(Ioi r).indicator (K r) := by ext t; by_cases h : r<t <;> simp [H,J,Set.indicator,h]
    rw [eq1,integral_indicator measurableSet_Ioi,intervalIntegral.integral_of_le hr.2]
    change _=∫ t,K r t ∂(volume.restrict (Ioc a b)).restrict (Ioi r)
    rw [Measure.restrict_restrict measurableSet_Ioi]
    congr 2
    ext x
    exact ⟨fun h => ⟨h.1,hr.1.trans h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))] with t ht
    have eq2 : (fun r => H (r,t))=(Iio t).indicator (fun r => K r t) := by ext r; by_cases h : r<t <;> simp [H,J,Set.indicator,h]
    rw [eq2,integral_indicator measurableSet_Iio,intervalIntegral.integral_of_le ht.1.le]
    change (∫ r,K r t ∂(volume.restrict (Ioc a b)).restrict (Iio t))=_
    rw [Measure.restrict_restrict measurableSet_Iio]
    have hset : Iio t ∩ Ioc a b=Ioo a t := by
      ext r
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.le.trans ht.2⟩⟩
    rw [hset,integral_Ioc_eq_integral_Ioo]
end KS.Stability