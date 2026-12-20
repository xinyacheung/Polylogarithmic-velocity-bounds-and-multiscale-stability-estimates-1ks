import KS.Stability.Clamped.ReverseAncestorChartCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

theorem reverse_affine_section_integrable {f : ℝ → ℝ} (h : Integrable f) (l w : ℝ) (hw : 0<w) :
    Integrable (fun x => f ((x-l)/w)) := by
  have H := h.comp_mul_right' (inv_ne_zero hw.ne')
  have R := (measurePreserving_add_right (volume : Measure ℝ) (-l)).integrable_comp_of_integrable H
  simpa only [Function.comp_def,sub_eq_add_neg,div_eq_mul_inv] using R

theorem reverse_affine_section_null (l w : ℝ) (hw : 0<w) :
    QuasiMeasurePreserving (fun x : ℝ => (x-l)/w) volume volume := by
  have H := ((volume : Measure ℝ).quasiMeasurePreserving_smul (inv_ne_zero hw.ne')).comp
    (measurePreserving_add_right (volume : Measure ℝ) (-l)).quasiMeasurePreserving
  simpa only [Function.comp_def,smul_eq_mul,sub_eq_add_neg,div_eq_inv_mul] using H

theorem reverse_affine_section_memLp {f : ℝ → ℝ} (h : MemLp f 2 volume) (l w : ℝ) (hw : 0<w) :
    MemLp (fun x => f ((x-l)/w)) 2 volume := by
  apply (memLp_two_iff_integrable_sq (h.aestronglyMeasurable.comp_quasiMeasurePreserving
    (reverse_affine_section_null l w hw))).mpr
  exact reverse_affine_section_integrable h.integrable_sq l w hw

theorem reverse_affine_primitive_AC {f : ℝ → ℝ} (h : Integrable f) (l w : ℝ) (hw : 0<w) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun x => ∫ y in (0:ℝ)..((x-l)/w),f y) a b := by
  let G := fun x => f ((x-l)/w)
  have I : Integrable G := reverse_affine_section_integrable h l w hw
  have Z (x : ℝ) : (∫ y in l..x,G y)=w*(∫ y in (0:ℝ)..((x-l)/w),f y) := by
    have H := intervalIntegral.integral_comp_div_add (a := l) (b := x) f hw.ne' (-l/w)
    have rr (s : ℝ) : s/w+-l/w=(s-l)/w := by ring
    simpa only [rr,sub_self,zero_div,smul_eq_mul,G] using H
  have J := (I.intervalIntegrable (a := a) (b := b)).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have K : ContDiff ℝ 1 (fun _ : ℝ => ∫ y in l..a,G y) := contDiff_const
  have A := ((K.contDiffOn.absolutelyContinuousOnInterval).add J).const_mul w⁻¹
  convert A using 1
  funext x
  change _=w⁻¹*((∫ y in l..a,G y)+(∫ y in a..x,G y))
  rw [intervalIntegral.integral_add_adjacent_intervals I.intervalIntegrable I.intervalIntegrable,Z,
    ←mul_assoc,inv_mul_cancel₀ hw.ne',one_mul]
end KS.Stability
