import KS.Stability.Localization.InteractionCubicMass
open Set MeasureTheory Filter
namespace KS.Stability
/-- Uniform boundedness is used only to justify finite-measure
integration. It disappears from the price of the actual cubic. -/
theorem local_interaction_cubic_kernel {Z H : Type*} [MeasurableSpace Z] [MeasurableSpace H]
    (μ : Measure Z) [IsFiniteMeasure μ] (π : Measure H) [IsProbabilityMeasure π]
    (u : Z→ℝ) (v : Z→H→ℝ) (su : StronglyMeasurable u) (sv : StronglyMeasurable (Function.uncurry v))
    {A M Q T : ℝ} (_ap : 0≤A) (mp : 0≤M) (bound : ∀ z,|u z|≤A ∧ ∀ h,|v z h|≤A)
    (mass : (∫ z,(u z)^2 ∂μ)≤T) (amp : ∀ᵐ z ∂μ,|∫ h,v z h ∂π|≤M)
    (inc : ∀ᵐ h ∂π,(∫ z,(u z-v z h)^4 ∂μ)≤Q) :
    (∫ z,|u z|^3 ∂μ)≤2*M*T+4*Real.sqrt T*Real.sqrt Q := by
  let m := fun z => ∫ h,v z h ∂π
  have sm : StronglyMeasurable m := sv.integral_prod_right'
  have u2 : MemLp u 2 μ := MemLp.of_bound su.aestronglyMeasurable A (Eventually.of_forall (fun z => (bound z).1))
  have g2 : MemLp (fun z => (u z-m z)^2) 2 μ := by
    apply MemLp.of_bound ((su.sub sm).pow 2).aestronglyMeasurable ((A+M)^2)
    filter_upwards [amp] with z hz
    change |(u z-m z)^2|≤(A+M)^2
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (bound z).1 hz)) 2
  have uc : Integrable (fun z => |u z|^3) μ := by
    apply memLp_one_iff_integrable.mp
    apply MemLp.of_bound (su.norm.pow 3).aestronglyMeasurable (A^3)
    exact Eventually.of_forall (fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]; exact pow_le_pow_left₀ (abs_nonneg _) (bound z).1 _)
  have vs (z : Z) : Integrable (v z) π := by
    apply memLp_one_iff_integrable.mp
    exact MemLp.of_bound (sv.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable A
      (Eventually.of_forall (fun h => (bound z).2 h))
  have joint : Integrable (fun w : Z×H => (u w.1-v w.1 w.2)^4) (μ.prod π) := by
    apply memLp_one_iff_integrable.mp
    apply MemLp.of_bound (((su.comp_measurable measurable_fst).sub sv).pow 4).aestronglyMeasurable ((A+A)^4)
    refine Eventually.of_forall fun w => ?_
    change |(u w.1-v w.1 w.2)^4|≤(A+A)^4
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (bound w.1).1 ((bound w.1).2 w.2))) 4
  have fourth := local_fourth_mollification μ π u v Q (Eventually.of_forall vs) joint ((su.sub sm).pow 4).aestronglyMeasurable inc
  have cost := local_interaction_cubic_mass μ u m mp amp u2 g2 uc
  apply cost.trans
  gcongr
end KS.Stability
