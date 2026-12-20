import KS.Stability.FiniteIntervals.HLTrueMeanCurrent
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
theorem finite_HL_slice_divergence_bound {a b l h : ℝ} (ab : a≤b) (lh : l≤h)
    (lhs rhs K : ℝ → ℝ → ℝ) (cf : ContinuousOn (Function.uncurry lhs) (Icc a b ×ˢ Icc l h))
    (cg : ContinuousOn (Function.uncurry rhs) (Icc a b ×ˢ Icc l h))
    (cK : ∀ t∈Icc a b,ContDiff ℝ 1 (K t)) (bd : ∀ t∈Icc a b,K t h=K t l)
    (pay : ∀ t∈Icc a b,∀ z∈Icc l h,lhs t z≤rhs t z+deriv (K t) z) :
    let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc l h))
    (∫ z,lhs z.1 z.2 ∂μ)≤∫ z,rhs z.1 z.2 ∂μ := by
  intro μ
  have L := finite_HL_rectangle_integrals ab lh lhs cf
  have R := finite_HL_rectangle_integrals ab lh rhs cg
  rw [L.2.2.2,R.2.2.2]
  apply intervalIntegral.integral_mono_on ab
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ab]; simp only [intervalIntegral.integral_of_le lh]
    exact L.1.integral_prod_left
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ab]; simp only [intervalIntegral.integral_of_le lh]
    exact R.1.integral_prod_left
  · intro t ht
    have d := (cK t ht).continuous_deriv (by norm_num)
    have I : IntervalIntegrable (deriv (K t)) volume l h := d.intervalIntegrable l h
    have Z := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z (_ : z∈uIcc l h) => ((cK t ht).differentiable (by norm_num) z).hasDerivAt) I
    rw [bd t ht,sub_self] at Z
    have H := intervalIntegral.integral_mono_on lh (L.2.2.1 t ht) ((R.2.2.1 t ht).add I) (pay t ht)
    rwa [intervalIntegral.integral_add (R.2.2.1 t ht) I,Z,add_zero] at H
end KS.Stability
