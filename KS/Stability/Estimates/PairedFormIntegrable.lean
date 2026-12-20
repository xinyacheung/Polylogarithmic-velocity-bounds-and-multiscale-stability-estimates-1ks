import KS.Stability.Estimates.PairedTimeFormLimits
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
theorem time_force_pair_integrable (F G : Lp CellL2 2 (volume : Measure ℝ))
    (h : ℝ) (hh : 0 ≤ h) :
    Integrable (fun r : ℝ => inner ℝ (∫ t in r..(r+h),F t) (G r)) volume := by
  apply (shift_pair_integrable F G h).integral_prod_right.congr
  apply Eventually.of_forall; intro r
  change (∫ z in Ioc (0:ℝ) h,inner ℝ (F (r+z)) (G r))=_
  rw [← intervalIntegral.integral_of_le hh]
  have he := intervalIntegral.integral_comp_add_left (f := fun t => F t) (a := (0:ℝ)) (b := h) r
  rw [add_zero] at he
  dsimp only
  rw [← he]
  apply Eq.symm
  apply inner_interval_integral_left _ _ hh
  simpa only [sub_self,add_sub_cancel_left] using (L2_interval_integrable F r (r+h)).comp_add_left r

theorem time_force_pair_shift_integrable (F G : Lp CellL2 2 (volume : Measure ℝ))
    (h : ℝ) (hh : 0 ≤ h) :
    Integrable (fun r : ℝ => inner ℝ (∫ t in r..(r+h),F t) (G (r+h))) volume := by
  apply (time_force_pair_integrable F (timeTranslation G h) h hh).congr
  filter_upwards [time_translation_ae G h] with r hr
  rw [hr]
end KS.Stability