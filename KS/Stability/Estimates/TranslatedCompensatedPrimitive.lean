import KS.Stability.Estimates.HeightUniformDriftLipschitz

open Set Filter MeasureTheory
open scoped NNReal Topology

namespace KS.Stability

/-- A single translated negative copy of the input is removed by taking its
moving-interval primitive. The possible support grows once by the shift. -/
noncomputable def translatedCompensatedPrimitive (d : ℝ) (z : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ r in x - d..x, z r

theorem hasDerivAt_translatedCompensatedPrimitive (d : ℝ) (z : ℝ → ℝ)
    (hz : Continuous z) (x : ℝ) :
    HasDerivAt (translatedCompensatedPrimitive d z) (z x - z (x-d)) x := by
  let G := fun t : ℝ => ∫ r in 0..t, z r
  have hd (t : ℝ) : HasDerivAt G (z t) t :=
    intervalIntegral.integral_hasDerivAt_right (hz.intervalIntegrable (μ := volume) 0 t)
      (hz.stronglyMeasurableAtFilter volume (𝓝 t)) hz.continuousAt
  let H := fun t : ℝ => ∫ r in 0..t, z (r-d)
  have hc : Continuous (fun r : ℝ => z (r-d)) := hz.comp (continuous_id.sub continuous_const)
  have hHd : HasDerivAt H (z (x-d)) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (μ := volume) 0 x)
      (hc.stronglyMeasurableAtFilter volume (𝓝 x)) hc.continuousAt
  apply (((hd x).fun_sub hHd).sub_const (G (-d))).congr_of_eventuallyEq
  filter_upwards with y
  have htranslate : H y = ∫ r in -d..y-d, z r := by
    simpa only [H, sub_eq_add_neg, zero_add] using
      (intervalIntegral.integral_comp_add_right (a := 0) (b := y) z (-d))
  have hleft := intervalIntegral.integral_add_adjacent_intervals
    (hz.intervalIntegrable (μ := volume) (0 : ℝ) (-d))
    (hz.intervalIntegrable (μ := volume) (-d) (y-d))
  have hright := intervalIntegral.integral_add_adjacent_intervals
    (hz.intervalIntegrable (μ := volume) (0 : ℝ) (y-d))
    (hz.intervalIntegrable (μ := volume) (y-d) y)
  change (∫ r in y-d..y, z r) = (∫ r in 0..y, z r) - H y - ∫ r in 0..-d, z r
  rw [htranslate]
  linear_combination hright + hleft

theorem translatedCompensatedPrimitive_eq_zero_outside {a b d : ℝ} (hd : 0 ≤ d)
    (z : ℝ → ℝ) (hz : ∀ x ∉ Icc a b, z x = 0) :
    ∀ x ∉ Icc a (b+d), translatedCompensatedPrimitive d z x = 0 := by
  intro x hx
  have hxd : x-d ≤ x := sub_le_self _ hd
  rw [translatedCompensatedPrimitive]
  calc
    _ = ∫ r in x-d..x, (0 : ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hxd
      intro r hr
      apply hz
      intro hm
      apply hx
      exact ⟨hm.1.trans hr.2.le, by linarith only [hm.2, hr.1]⟩
    _ = 0 := by simp

/-- The compensating copy has exactly the same total mass on the real line. -/
theorem translatedCompensatedSlope_integral_zero (d : ℝ) (z : ℝ → ℝ)
    (hz : Integrable z volume) :
    (∫ x, z x - z (x-d)) = 0 := by
  have hmp : MeasurePreserving (fun x : ℝ => x-d) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-d)
  have he : MeasurableEmbedding (fun x : ℝ => x-d) := by
    rw [show (fun x : ℝ => x - d) = (MeasurableEquiv.addRight (-d) : ℝ ≃ᵐ ℝ) from
      funext fun x => sub_eq_add_neg x d]
    exact (MeasurableEquiv.addRight (-d)).measurableEmbedding
  have hz' : Integrable (fun x => z (x-d)) volume := hmp.integrable_comp_of_integrable hz
  calc
    _ = (∫ x, z x) - ∫ x, z (x-d) := integral_sub hz hz'
    _ = 0 := by rw [hmp.integral_comp he z, sub_self]


end KS.Stability
