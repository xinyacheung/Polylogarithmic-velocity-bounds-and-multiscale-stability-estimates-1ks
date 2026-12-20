import KS.Stability.Estimates.PairedFormIntegrable
import KS.Stability.Estimates.PairedInteriorTime
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- Fixed-window product law, retaining the actual weak forces and the full
time derivative of the transfer. Finite-difference splitting is needed only
for small positive increments fully contained in the slab. -/
theorem paired_slab_balance
    (F G Q P : Lp CellL2 2 (volume : Measure ℝ)) (E : ℝ → ℝ)
    (J : ℝ → ℝ → ℝ) (cost a b T : ℝ) (ha : 0≤a) (hab : a≤b) (hb : b<T)
    (hm : AEStronglyMeasurable E volume) (hI : ∀ a b,IntervalIntegrable E volume a b)
    (ca : ContinuousWithinAt E (Ioi a) a) (cb : ContinuousWithinAt E (Ioi b) b)
    (hJ : ∀ h ∈ Ioo (0:ℝ) (T-b),IntervalIntegrable (J h) volume a b)
    (hcost : Tendsto (fun h : ℝ => h⁻¹*(∫ r in a..b,J h r)) (𝓝[>] 0) (𝓝 cost))
    (hSplit : ∀ h>0,∀ᵐ r ∂(volume : Measure ℝ),r ∈ Ioc 0 T → r+h ∈ Ioc 0 T →
       E (r+h)-E r=inner ℝ (∫ t in r..(r+h),F t) (Q (r+h))-
         inner ℝ (∫ t in r..(r+h),G t) (P r)+J h r) :
    E b-E a=(∫ r in a..b,inner ℝ (F r) (Q r))-(∫ r in a..b,inner ℝ (G r) (P r))+cost := by
  apply tendsto_nhds_unique (difference_quotient_fixed_window E hm hI a b ca cb)
  refine ((paired_time_form_limits F G Q P a b hab).add hcost).congr' ?_
  have sm : ∀ᶠ h : ℝ in 𝓝[>] 0,h<T-b :=
    (eventually_lt_nhds (sub_pos.mpr hb)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),sm] with h hh hsmall
  let L := fun r => inner ℝ (∫ t in r..(r+h),F t) (Q (r+h))
  let R := fun r => inner ℝ (∫ t in r..(r+h),G t) (P r)
  have he : (∫ r in a..b,E (r+h)-E r)=∫ r in a..b,L r-R r+J h r := by
    rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (μ := volume) (s := Ioc a b) (hSplit h hh),
      ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))] with r hr hs
    exact hr ⟨ha.trans_lt hs.1,hs.2.trans hb.le⟩
      ⟨add_pos (ha.trans_lt hs.1) hh,by linarith only [hs.2,hsmall]⟩
  have hL : IntervalIntegrable L volume a b := (time_force_pair_shift_integrable F Q h hh.le).intervalIntegrable
  have hR : IntervalIntegrable R volume a b := (time_force_pair_integrable G P h hh.le).intervalIntegrable
  change h⁻¹*(∫ r in a..b,L r)-h⁻¹*(∫ r in a..b,R r)+h⁻¹*(∫ r in a..b,J h r)=_
  rw [he,intervalIntegral.integral_add (hL.sub hR) (hJ h ⟨hh,hsmall⟩),intervalIntegral.integral_sub hL hR]
  ring
end KS.Stability