import KS.Stability.Clamped.ReverseZeroExtensionJet
import KS.Stability.Clamped.CurvatureSlicesTransferExtend
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

/-- At each interior point the continuous primitive selected by dense
extension agrees with the volume integral of the genuine L² representative. -/
theorem volterra_continuous_integral (z : CellL2) (u : Icc (0:ℝ) 1) :
    volterraContinuous z u = ∫ y in (0:ℝ)..u.val,z y := by
  let S := Ioc (0:ℝ) u.val
  let c := S.indicator (fun _ : ℝ => (1:ℝ))
  have hc : MemLp c 2 cellMeasure := (memLp_const (1:ℝ)).indicator measurableSet_Ioc.nullMeasurableSet
  let J := hc.toLp c
  have E (w : CellL2) : inner ℝ w J = ∫ y in (0:ℝ)..u.val,w y := by
    rw [cell_inner_from_reps (f := (w:ℝ → ℝ)) (g := c) (by rfl) hc.coeFn_toLp.symm,
      intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le u.property.1]
    have eq : (fun y : ℝ => w y*c y)=S.indicator (fun y => w y) := by
      funext y
      by_cases h : y∈S <;> simp [c,h]
    rw [eq,setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr]
    exact Ioc_subset_Ioc le_rfl u.property.2
  rw [←E]
  apply cell_restrict_dense.induction_on
    (p := fun w => volterraContinuous w u=inner ℝ w J) z
    (isClosed_eq (by fun_prop) (by fun_prop))
  intro f
  rw [volterra_continuous_on_continuous,E]
  change (∫ y in (0:ℝ)..u.val,f y)=_
  rw [intervalIntegral.integral_of_le u.property.1,intervalIntegral.integral_of_le u.property.1]
  apply integral_congr_ae
  exact ae_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl u.property.2) le_rfl)
    (cell_restrict_ae f).symm
end KS.Stability
