import KS.Stability.Estimates.TranslatedCompensatedPrimitiveNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

open Set Filter MeasureTheory
open scoped ENNReal
namespace KS.Stability

/-- The compensated primitive of a rough L² input is locally absolutely
continuous, with its original input minus its translate as derivative. -/
theorem rough_compensation_AC (d : ℝ) (z : ℝ → ℝ) (hz : MemLp z 2 volume) :
    (∀ a b, AbsolutelyContinuousOnInterval (translatedCompensatedPrimitive d z) a b) ∧
    (∀ᵐ x ∂volume, HasDerivAt (translatedCompensatedPrimitive d z) (z x-z (x-d)) x) := by
  let v := fun x => z x-z (x-d)
  have mp : MeasurePreserving (fun x : ℝ => x-d) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-d)
  have ht : MemLp (fun x => z (x-d)) 2 volume := hz.comp_measurePreserving mp
  have hv : MemLp v 2 volume := hz.sub ht
  have I (f : ℝ → ℝ) (hf : MemLp f 2 volume) (a b : ℝ) : IntervalIntegrable f volume a b :=
    intervalIntegrable_iff.mpr (((hf.locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have he (a : ℝ) : translatedCompensatedPrimitive d z = fun x =>
      translatedCompensatedPrimitive d z a + ∫ r in a..x, v r := by
    funext x
    simp only [translatedCompensatedPrimitive,v,intervalIntegral.integral_sub (I z hz a x) (I _ ht a x),
      intervalIntegral.integral_comp_sub_right]
    have H := intervalIntegral.integral_add_adjacent_intervals (I z hz (a-d) a) (I z hz a x)
    have H' := intervalIntegral.integral_add_adjacent_intervals (I z hz (a-d) (x-d)) (I z hz (x-d) x)
    linarith only [H,H']
  constructor
  · intro a b
    rw [he a]
    exact ((LipschitzWith.const (α := ℝ) _).lipschitzOnWith.absolutelyContinuousOnInterval).add
      ((I v hv a b).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  · filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral (hv.locallyIntegrable (by norm_num))] with x hx
    rw [he 0]
    exact (hx 0).const_add _

theorem rough_compensation_congr (d : ℝ) {z z' : ℝ → ℝ} (h : z =ᵐ[volume] z') :
    translatedCompensatedPrimitive d z = translatedCompensatedPrimitive d z' := by
  funext x
  exact intervalIntegral.integral_congr_ae (Filter.Eventually.mono h (fun _ hx _ => hx))

end KS.Stability