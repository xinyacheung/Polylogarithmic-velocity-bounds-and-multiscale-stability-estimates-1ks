import KS.Stability.Estimates.PairedSlabBalance
open Set Filter MeasureTheory
open scoped Topology InnerProduct
namespace KS.Stability
/-- On an interior slab, integrability of the wall difference follows from
the exact split and local integrability of the pairing and both force terms. -/
theorem paired_split_integrability (F G Q P : Lp CellL2 2 (volume : Measure ℝ))
    (E : ℝ → ℝ) (J : ℝ → ℝ → ℝ) (a b T : ℝ) (ha : 0≤a) (hab : a≤b) (hb : b<T)
    (hi : ∀ a b,IntervalIntegrable E volume a b)
    (hs : ∀ h>0,∀ᵐ r ∂(volume : Measure ℝ),r ∈ Ioc 0 T → r+h ∈ Ioc 0 T →
       E (r+h)-E r=inner ℝ (∫ t in r..(r+h),F t) (Q (r+h))-
         inner ℝ (∫ t in r..(r+h),G t) (P r)+J h r) :
    ∀ h ∈ Ioo (0:ℝ) (T-b),IntervalIntegrable (J h) volume a b := by
  intro h hh
  have he : IntervalIntegrable (fun r => E (r+h)) volume a b := by
    simpa only [add_sub_cancel_right] using (hi (a+h) (b+h)).comp_add_right h
  have hl := (time_force_pair_shift_integrable F Q h hh.1.le).intervalIntegrable (a := a) (b := b)
  have hr := (time_force_pair_integrable G P h hh.1.le).intervalIntegrable (a := a) (b := b)
  apply (((he.sub (hi a b)).sub hl).add hr).congr_ae
  rw [uIoc_of_le hab]
  filter_upwards [ae_restrict_of_ae (μ := volume) (s := Ioc a b) (hs h hh.1),
    ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))] with r H m
  have H' := H ⟨ha.trans_lt m.1,m.2.trans hb.le⟩
      ⟨add_pos (ha.trans_lt m.1) hh.1,by linarith only [m.2,hh.2]⟩
  change (E (r+h)-E r-inner ℝ (∫ t in r..(r+h),F t) (Q (r+h)))+inner ℝ (∫ t in r..(r+h),G t) (P r)=J h r
  linarith only [H']
end KS.Stability