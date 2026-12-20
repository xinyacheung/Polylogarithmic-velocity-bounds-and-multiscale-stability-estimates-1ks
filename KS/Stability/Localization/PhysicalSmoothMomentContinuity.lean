import KS.Stability.Localization.PhysicalContinuousTimeSlot
import KS.Stability.Localization.PhysicalSmoothSpaceSlots
import KS.Stability.Localization.PhysicalSmoothHeightContinuity
open Set MeasureTheory Filter
namespace KS.Stability
/-- The averaged square is continuous even at the time faces, and the
interior derivative estimate determines the same continuous time slot
almost everywhere for the physical product volume. -/
theorem local_physical_smooth_moment_continuity (a b : ℝ) (ab : a≤b) (u : ℝ→ℝ→ℝ)
    (cu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ Icc (-1:ℝ) 1))
    (k : ℝ→ℝ) (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (sp : 0<s) (ss : 2*s<1/2)
    (ck : Continuous k) (supp : Function.support k⊆Ioo s (2*s))
    (density : ∀ f : ℝ→ℝ,(∫ h,f h ∂π)=∫ h,k h*f h) :
    let m := fun t c => ∫ h,(u t (c+h))^2 ∂π
    let R := Icc a b ×ˢ Icc (-(1/2):ℝ) (1/2)
    ContinuousOn (Function.uncurry m) R := by
  intro m R
  let v := fun t y => (u t y)^2
  have C : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ Icc (-1:ℝ) 1) := by
    apply (cu.pow 2).congr; intro z _; exact (Pi.pow_apply (Function.uncurry u) 2 z).symm
  have H := local_translated_integral_continuity a b (-1) 1 ab (by norm_num) v k ck C
  apply (H.mono (show R⊆Icc a b ×ˢ Set.univ from fun z hz => ⟨hz.1,mem_univ _⟩)).congr
  intro z hz
  exact local_kernel_probability_slice k π s z.2 sp ss hz.2 supp density (v z.1)

theorem local_time_slot_ae_unique (a b l h : ℝ) (S T m : ℝ→ℝ→ℝ) (E : ℝ)
    (dt : ∀ t∈Ioo a b,∀ c∈Icc l h,HasDerivAt (fun v => S v c) (T t c) t)
    (price : ∀ t∈Ioo a b,∀ c∈Icc l h,∃ q,HasDerivAt (fun v => S v c) q t ∧ |q+m t c/2|≤E) :
    let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc l h))
    ∀ᵐ z ∂μ,|T z.1 z.2+m z.1 z.2/2|≤E := by
  intro μ
  have R : ∀ᵐ z ∂μ,z∈Ioo a b ×ˢ Icc l h := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioo.prod measurableSet_Icc)).2
    have ne : ∀ᵐ t ∂volume.restrict (Ioc a b),t≠b := ae_restrict_of_ae (by rw [ae_iff]; simpa only [not_not,Set.ofPred_eq_eq_singleton] using (measure_singleton b : volume ({b} : Set ℝ)=0) : ∀ᵐ t : ℝ ∂volume,t≠b)
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ne] with t ht nt
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with c hc
    exact ⟨⟨ht.1,lt_of_le_of_ne ht.2 nt⟩,mem_Icc_of_Ioc hc⟩
  filter_upwards [R] with z hz
  obtain ⟨q,d,bound⟩ := price _ hz.1 _ hz.2
  rwa [(dt _ hz.1 _ hz.2).unique d]
end KS.Stability
