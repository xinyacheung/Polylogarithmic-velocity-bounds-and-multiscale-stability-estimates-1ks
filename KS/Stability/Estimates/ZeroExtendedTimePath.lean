import KS.Stability.Clamped.PhysicalTimeDerivative
import KS.Stability.Estimates.EnergyTimeAverages
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}
noncomputable def timeExtend (Z : TimeL2 T) : Lp CellL2 2 (volume : Measure ℝ) :=
  let Z₀ := (Ioc (0:ℝ) T.val).indicator (fun r => Z r)
  let hz : MemLp Z₀ 2 (volume : Measure ℝ) := (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr (Lp.memLp Z)
  hz.toLp _
theorem time_extend_ae (Z : TimeL2 T) :
    timeExtend Z =ᵐ[(volume : Measure ℝ)] (Ioc (0:ℝ) T.val).indicator (fun r => Z r) := by
  unfold timeExtend
  exact MemLp.coeFn_toLp _
theorem time_extend_restrict (Z : TimeL2 T) : timeExtend Z =ᵐ[timeMeasure T] Z := by
  filter_upwards [ae_restrict_of_ae (μ := volume) (s := Ioc (0:ℝ) T.val) (time_extend_ae Z),
    ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := T.val))] with r hr hs
  rw [hr,indicator_of_mem hs]

/-- Globally square-integrable force and curvature profiles belonging to the
same actual path. Their values outside the time slab are set to zero. -/
theorem clamped_energy_time_profiles (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (s : ℝ) (hs : 0<s) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t) (v e M : ℝ) (f : CellL2)
    (W : ClampedEvolution φ hφ s l d v e M f) :
    ∃ F : Lp CellL2 2 (volume : Measure ℝ),
      (∀ᵐ r ∂(volume : Measure ℝ),r ∉ Ioc (0:ℝ) T.val → F r=0) ∧
      (∀ᵐ r ∂timeMeasure T,W.path (projIcc 0 T.val T.property r)=
        curvatureReconstruct (timeExtend W.curvature r)) ∧
      ∀ t : TimeInterval T,cellResolventD2 (W.path t-f)=∫ r in (0:ℝ)..t.val,F r := by
  obtain ⟨B,hB,H⟩ := clamped_physical_time_derivative φ hφ s hs l d hd v e M f W
  let Z := hB.toLp _
  let F := timeExtend Z
  refine ⟨F,?_,?_,fun t => (H t).trans ?_⟩
  · filter_upwards [time_extend_ae Z] with r hr
    intro hs; rw [hr,indicator_of_notMem hs]
  · filter_upwards [clamped_curvature_slices W,time_extend_restrict W.curvature] with r hr hz
    rw [hz]; exact hr.1
  · rw [intervalIntegral.integral_of_le t.property.1,intervalIntegral.integral_of_le t.property.1]
    apply integral_congr_ae
    have hz := (time_extend_restrict Z).trans (MemLp.coeFn_toLp hB)
    exact ae_mono (Measure.restrict_mono_set (μ := (volume : Measure ℝ)) (Ioc_subset_Ioc_right t.property.2)) hz.symm
end KS.Stability