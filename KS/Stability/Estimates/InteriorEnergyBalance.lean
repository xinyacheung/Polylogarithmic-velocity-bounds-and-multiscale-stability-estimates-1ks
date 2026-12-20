import KS.Stability.PhysicalSpace.ActualTimeEnergyIncrement
import KS.Stability.Estimates.IntegratedCurvaturePair
import KS.Stability.Estimates.PairedInteriorTime
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- An energy increment on the actual past slab gives an integral balance at
interior times. Both curvatures in the increment come from the same L² path. -/
theorem interior_energy_balance (E : ℝ → ℝ) (F Z : Lp CellL2 2 (volume : Measure ℝ))
    (T a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b<T)
    (hm : AEStronglyMeasurable E volume) (hI : ∀ a b,IntervalIntegrable E volume a b)
    (ca : ContinuousWithinAt E (Ioi a) a) (cb : ContinuousWithinAt E (Ioi b) b)
    (H : ∀ h : ℝ,∀ᵐ r ∂(volume : Measure ℝ), r ∈ Ioc 0 T → r+h ∈ Ioc 0 T →
      E (r+h)-E r=inner ℝ (∫ t in r..(r+h),F t) (Z (r+h)+Z r)) :
    E b-E a=∫ r in a..b,inner ℝ (F r) ((Z+Z) r) := by
  let A := fun h : ℝ => timeTranslation Z h+Z
  have hA : Tendsto A (𝓝[>] (0:ℝ)) (𝓝 (Z+Z)) := by
    have h := ((timeTranslation Z).continuous.continuousAt (x := (0:ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    rw [time_translation_zero] at h
    exact h.add tendsto_const_nhds
  have D := integrated_curvature_pair F (Z+Z) A hA a b hab
  have K := difference_quotient_fixed_window E hm hI a b ca cb
  apply tendsto_nhds_unique K
  refine D.congr' ?_
  have sm : ∀ᶠ h : ℝ in 𝓝[>] 0,h<T-b :=
    (eventually_lt_nhds (sub_pos.mpr hb)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),sm] with h hh hsmall
  congr 1
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab]
  apply integral_congr_ae
  have eqA := (Lp.coeFn_add (timeTranslation Z h) Z).and (time_translation_ae Z h)
  filter_upwards [ae_restrict_of_ae (μ := volume) (s := Ioc a b) (H h),
    ae_restrict_of_ae (μ := volume) (s := Ioc a b) eqA,
    ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b))] with r hr hA hrab
  have h₀ : r ∈ Ioc 0 T := ⟨ha.trans_lt hrab.1,hrab.2.trans hb.le⟩
  have h₁ : r+h ∈ Ioc 0 T := ⟨add_pos h₀.1 hh,by linarith only [hrab.2,hsmall]⟩
  rw [hr h₀ h₁]
  change inner ℝ _ ((timeTranslation Z h+Z) r)=_
  rw [hA.1]; simp only [Pi.add_apply,hA.2]
end KS.Stability