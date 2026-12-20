import KS.Stability.Clamped.PhysicalReverseForce
import KS.Stability.Clamped.ReverseZeroExtensionJet
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}
theorem time_slab_reflect_ae {p : ℝ → Prop} (hp : ∀ᵐ r ∂timeMeasure T,p r) :
    ∀ᵐ r ∂timeMeasure T,p (T.val-r) := by
  have H := (ae_restrict_iff' measurableSet_Ioc).mp hp
  have K := (volume.measurePreserving_sub_left T.val).quasiMeasurePreserving.ae H
  apply (ae_restrict_iff' measurableSet_Ioc).mpr
  filter_upwards [K,Ico_ae_eq_Ioc (μ := (volume : Measure ℝ)) (a := (0:ℝ)) (b := T.val)] with r hr hs
  intro hi
  have hco : r ∈ Ico (0:ℝ) T.val := (show (r∈Ico (0:ℝ) T.val)=(r∈Ioc (0:ℝ) T.val) from hs) ▸ hi
  exact hr ⟨sub_pos.mpr hco.2,sub_le_self _ hco.1⟩

theorem chronological_reverse_jet {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {g : CellL2}
    (W : ReverseClampedEvolution φ hφ s l d v e M g) :
    let Z := timeReflection T.val (timeExtend W.ageCurvature)
    ∀ᵐ r ∂timeMeasure T,CellZeroTraceJet
      (W.physicalPath (projIcc 0 T.val T.property r)) (cellVolterra (Z r)) (Z r) := by
  intro Z
  have hp := time_slab_reflect_ae W.toCurvaturePath.zero_trace_jet
  have ht := time_slab_reflect_ae (time_extend_restrict W.ageCurvature)
  have he := ae_restrict_of_ae (μ := volume) (s := Ioc (0:ℝ) T.val)
    (time_reflection_ae T.val (timeExtend W.ageCurvature))
  filter_upwards [hp,ht,he,ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := T.val))] with r hP hT hE hr
  have h₀ := mem_Icc_of_Ioc hr
  have h₁ : T.val-r ∈ Icc (0:ℝ) T.val := ⟨sub_nonneg.mpr hr.2,sub_le_self _ hr.1.le⟩
  change Z r=timeExtend W.ageCurvature (T.val-r) at hE
  rw [hE,hT]
  change CellZeroTraceJet (W.agePath (timeReverse T (projIcc 0 T.val T.property r))) _ _
  rw [projIcc_of_mem T.property h₀]
  change CellZeroTraceJet (W.agePath ⟨T.val-r,h₁⟩) _ _
  change CellZeroTraceJet (W.agePath (projIcc 0 T.val T.property (T.val-r))) _ _ at hP
  simp only [ReverseClampedEvolution.toCurvaturePath,projIcc_of_mem T.property h₁] at hP
  convert hP using 1; rfl
end KS.Stability
