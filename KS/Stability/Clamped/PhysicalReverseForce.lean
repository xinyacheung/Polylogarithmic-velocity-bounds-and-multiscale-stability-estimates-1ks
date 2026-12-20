import KS.Stability.Clamped.ReverseBilinearTimeLaw
import KS.Stability.Estimates.ZeroExtendedTimePath
import Mathlib.MeasureTheory.Group.Arithmetic
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}
noncomputable def timeReflection (a : ℝ) (Z : Lp CellL2 2 (volume : Measure ℝ)) :
    Lp CellL2 2 (volume : Measure ℝ) :=
  Lp.compMeasurePreserving (fun t : ℝ => a-t) (volume.measurePreserving_sub_left a) Z
theorem time_reflection_ae (a : ℝ) (Z : Lp CellL2 2 (volume : Measure ℝ)) :
    timeReflection a Z =ᵐ[(volume : Measure ℝ)] fun t : ℝ => Z (a-t) :=
  Lp.coeFn_compMeasurePreserving _ _
/-- Reflect the zero-extended age force into increasing physical time, retaining
the minus sign and the original two endpoints. -/
theorem physical_reverse_force_increments (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (s : ℝ) (hs : 0<s) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t) (v e M : ℝ) (g : CellL2)
    (W : ReverseClampedEvolution φ hφ s l d v e M g) :
    ∃ G : Lp CellL2 2 (volume : Measure ℝ),∀ t u : TimeInterval T,t.val≤u.val →
      cellResolventD2 (W.physicalPath u-W.physicalPath t)=-(∫ r in t.val..u.val,G r) := by
  obtain ⟨b,c,hc⟩ := reverse_lower_coefficients φ hφ s hs l d hd v e
  let B := explicitCurvatureTimeGenerator (d.comp (timeReverse T)) (fun t => hd (timeReverse T t)) b c
  let F := fun r => B (projIcc 0 T.val T.property r) (W.ageCurvature r)
  have hi : MemLp F 2 (timeMeasure T) := (reverse_explicit_bilinear_time_law φ hφ s l d hd v e M g W b c hc).1
  let Z := timeExtend (hi.toLp F)
  refine ⟨timeReflection T.val Z,fun t u htu => ?_⟩
  rw [reverse_explicit_physical_increment φ hφ s l d hd v e M g W b c hc t u]
  congr 1
  have hr : timeReflection T.val Z =ᵐ[(volume : Measure ℝ)] fun r => Z (T.val-r) := time_reflection_ae _ _
  have reflection_eq : (∫ r in t.val..u.val,timeReflection T.val Z r) = ∫ r in (T.val-u.val)..(T.val-t.val),Z r := by
    rw [← intervalIntegral.integral_comp_sub_left]
    apply intervalIntegral.integral_congr_ae
    exact hr.mono (fun _ h _ => h)
  rw [reflection_eq,intervalIntegral.integral_of_le (sub_le_sub_left htu _),intervalIntegral.integral_of_le (sub_le_sub_left htu _)]
  apply integral_congr_ae
  have hZ : Z =ᵐ[timeMeasure T] F := (time_extend_restrict _).trans hi.coeFn_toLp
  apply ae_mono (Measure.restrict_mono_set (μ := (volume : Measure ℝ)) _) hZ.symm
  exact Ioc_subset_Ioc (sub_nonneg.mpr u.property.2) (sub_le_self _ t.property.1)
end KS.Stability
