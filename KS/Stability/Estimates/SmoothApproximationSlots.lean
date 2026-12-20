import KS.Stability.Estimates.MollifiedAxisDerivative
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ContDiff Topology Convolution
namespace KS.Stability
local instance : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
  (inferInstance : ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure)
noncomputable def testBump (n : ℕ) : ContDiffBump (0 : ℝ × ℝ) :=
  let ε : ℝ := ((n:ℝ)+1)⁻¹
  ⟨ε/2,ε,half_pos (by dsimp [ε]; positivity),half_lt_self (by dsimp [ε]; positivity)⟩
noncomputable def smoothTestSlot (n : ℕ) (g : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  (testBump n).normed volume ⋆[lsmul ℝ ℝ,volume] g
theorem test_bump_radius : Tendsto (fun n => (testBump n).rOut) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0)
  simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
theorem smooth_test_slot_ae (g : ℝ × ℝ → ℝ) (hg : LocallyIntegrable g volume) :
    ∀ᵐ r ∂(volume : Measure ℝ),∀ᵐ y ∂(volume : Measure ℝ),
      Tendsto (fun n => smoothTestSlot n g (r,y)) atTop (𝓝 (g (r,y))) := by
  have H := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable test_bump_radius
    (K := 2) (Eventually.of_forall (fun n => by change ((n:ℝ)+1)⁻¹≤2*(((n:ℝ)+1)⁻¹/2); linarith)) hg
  exact Measure.ae_ae_of_ae_prod H
theorem smooth_test_slot_contDiff (n : ℕ) (g : ℝ × ℝ → ℝ) (hg : LocallyIntegrable g volume) :
    ContDiff ℝ ∞ (smoothTestSlot n g) :=
  (testBump n).hasCompactSupport_normed.contDiff_convolution_left _ (testBump n).contDiff_normed hg
theorem smooth_test_slot_endpoint (g : ℝ × ℝ → ℝ) (hg : Continuous g) (z : ℝ × ℝ) :
    Tendsto (fun n => smoothTestSlot n g z) atTop (𝓝 (g z)) :=
  ContDiffBump.convolution_tendsto_right_of_continuous test_bump_radius hg z
theorem smooth_test_slot_derivative (n : ℕ) (h g : ℝ × ℝ → ℝ) (hh : Measurable h) (hg : Measurable g)
    (M : ℝ) (hm : ∀ z,|h z|≤M) (v : ℝ × ℝ) (K : ℝ≥0)
    (hLip : ∀ z,LipschitzWith K (fun t : ℝ => h (z+t • v)))
    (hD : ∀ᵐ z ∂volume,HasDerivAt (fun t : ℝ => h (z+t • v)) (g z) 0) (x : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ => smoothTestSlot n h (x+t • v)) (smoothTestSlot n g x) 0 := by
  let k := (testBump n).normed (volume : Measure (ℝ × ℝ))
  have hk : Integrable k volume := (testBump n).integrable_normed
  have H := mollified_axis_derivative k h g hk hh hg M hm v K hLip hD x
  simpa only [smoothTestSlot,convolution_def,lsmul_apply,smul_eq_mul,sub_add_eq_add_sub] using H
theorem smooth_test_slot_bound (n : ℕ) (g : ℝ × ℝ → ℝ) (M : ℝ)
    (hg : ∀ᵐ z ∂volume,|g z|≤M) (x : ℝ × ℝ) : |smoothTestSlot n g x|≤M := by
  let k := (testBump n).normed (volume : Measure (ℝ × ℝ))
  have hi : Integrable k volume := (testBump n).integrable_normed
  have H := norm_integral_le_of_norm_le (hi.mul_const M) (f := fun z => k z*g (x-z)) (by
    filter_upwards [(plane_measure_preserving_reflection x).quasiMeasurePreserving.ae hg] with z hz
    rw [norm_mul,Real.norm_eq_abs (k z),abs_of_nonneg ((testBump n).nonneg_normed z)]
    exact mul_le_mul_of_nonneg_left hz ((testBump n).nonneg_normed z))
  change |∫ z,k z*g (x-z) ∂volume|≤M
  simpa only [Real.norm_eq_abs,integral_mul_const,k,(testBump n).integral_normed,one_mul] using H
end KS.Stability