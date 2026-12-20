import KS.Stability.Clamped.PhysicalReverseForce
import KS.Stability.Estimates.ZeroTracePhysicalBilinear
import KS.Stability.Estimates.EnergyTimeAveragePair
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}
noncomputable def globalOperatorForce (B : GreenFamily T) (Z : TimeL2 T) :
    Lp CellL2 2 (volume : Measure ℝ) :=
  timeExtend ((time_operator_memLp B Z).toLp _)
theorem global_operator_force_ae (B : GreenFamily T) (Z : TimeL2 T) :
    globalOperatorForce B Z =ᵐ[timeMeasure T] fun r => B (projIcc 0 T.val T.property r) (Z r) :=
  (time_extend_restrict _).trans (time_operator_memLp B Z).coeFn_toLp

theorem global_force_increment (B : GreenFamily T) (Z : TimeL2 T)
    (w : TimeInterval T → CellL2) (f : CellL2)
    (H : ∀ t : TimeInterval T,cellResolventD2 (w t-f)=
      ∫ r in (0:ℝ)..t.val,B (projIcc 0 T.val T.property r) (Z r))
    (t u : TimeInterval T) :
    cellResolventD2 (w u-w t)=∫ r in t.val..u.val,globalOperatorForce B Z r := by
  let F := globalOperatorForce B Z
  have K (a : TimeInterval T) : cellResolventD2 (w a-f)=∫ r in (0:ℝ)..a.val,F r := by
    rw [H a,intervalIntegral.integral_of_le a.property.1,intervalIntegral.integral_of_le a.property.1]
    apply integral_congr_ae
    exact ae_mono (Measure.restrict_mono_set (μ := (volume : Measure ℝ)) (Ioc_subset_Ioc_right a.property.2))
      (global_operator_force_ae B Z).symm
  have I := intervalIntegral.integral_add_adjacent_intervals (L2_interval_integrable F 0 t.val)
    (L2_interval_integrable F t.val u.val)
  change _=∫ r in t.val..u.val,F r
  rw [← add_sub_cancel_left (∫ r in (0:ℝ)..t.val,F r) (∫ r in t.val..u.val,F r),I,← K u,← K t,← map_sub]
  congr 1; abel

theorem global_reverse_force_increment (B : GreenFamily T) (Z : TimeL2 T)
    (w : TimeInterval T → CellL2) (g : CellL2)
    (H : ∀ t : TimeInterval T,cellResolventD2 (w t-g)=
      ∫ r in (0:ℝ)..t.val,B (projIcc 0 T.val T.property r) (Z r))
    (t u : TimeInterval T) :
    cellResolventD2 (w (timeReverse T u)-w (timeReverse T t))=
      -(∫ r in t.val..u.val,timeReflection T.val (globalOperatorForce B Z) r) := by
  rw [global_force_increment B Z w g H]
  let F := globalOperatorForce B Z
  have K : (∫ r in t.val..u.val,timeReflection T.val F r) =
      ∫ r in (T.val-u.val)..(T.val-t.val),F r := by
    rw [← intervalIntegral.integral_comp_sub_left]
    exact intervalIntegral.integral_congr_ae ((time_reflection_ae _ _).mono fun _ h _ => h)
  rw [K,← intervalIntegral.integral_symm]; rfl
end KS.Stability