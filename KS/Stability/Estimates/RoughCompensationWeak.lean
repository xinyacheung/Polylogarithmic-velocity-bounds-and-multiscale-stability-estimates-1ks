import KS.Stability.Estimates.RoughCompensationBound
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace KS.Stability

/-- Global weak derivative identity for the rough compensated primitive.
No compactness or differentiability of the input is needed. -/
theorem rough_compensation_weak (d : ℝ) (hd : 0 ≤ d) (z : ℝ → ℝ)
    (hz : MemLp z 2 volume) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (hdec : Tendsto ψ (cocompact ℝ) (𝓝 0))
    (h₁ : Integrable (fun x => translatedCompensatedPrimitive d z x * deriv ψ x))
    (h₂ : Integrable (fun x => (z x-z (x-d))*ψ x)) :
    (∫ x, translatedCompensatedPrimitive d z x*deriv ψ x) = -(∫ x, (z x-z (x-d))*ψ x) := by
  let P := translatedCompensatedPrimitive d z
  let v := fun x => z x-z (x-d)
  obtain ⟨AC,D⟩ := rough_compensation_AC d z hz
  have HC : Tendsto (fun x => P x*ψ x) (cocompact ℝ) (𝓝 0) :=
    bdd_le_mul_tendsto_zero' _ (Eventually.of_forall (rough_compensation_pointwise d hd z hz)) hdec
  have hb : Tendsto (fun t : ℝ => -t) atTop atBot := tendsto_neg_atTop_atBot
  have hleft := intervalIntegral_tendsto_integral h₁ hb (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id)
  have hright := intervalIntegral_tendsto_integral h₂ hb (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id)
  have hEnds := ((HC.mono_left atTop_le_cocompact).sub
    ((HC.mono_left atBot_le_cocompact).comp hb)).sub hright
  apply tendsto_nhds_unique hleft
  simpa only [sub_zero,zero_sub] using hEnds.congr' (Eventually.of_forall (fun t : ℝ => by
    have H := (AC (-t) t).integral_mul_deriv_eq_deriv_mul
      (hψ.contDiffOn.absolutelyContinuousOnInterval (a := -t) (b := t))
    have he : (∫ x in -t..t, deriv P x*ψ x) = ∫ x in -t..t, v x*ψ x := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [D] with x hx using fun _ => congrArg (fun r : ℝ => r*ψ x) hx.deriv
    change P t*ψ t-P (-t)*ψ (-t)-(∫ x in -t..t, v x*ψ x) = ∫ x in -t..t, P x*deriv ψ x
    rw [← he]
    exact H.symm))

end KS.Stability