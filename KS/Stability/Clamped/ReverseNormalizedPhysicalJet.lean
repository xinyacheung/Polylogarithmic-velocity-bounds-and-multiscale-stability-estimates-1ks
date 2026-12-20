import KS.Stability.Clamped.ReverseNormalizedPhysicalGraph
import KS.Stability.JointWalls.WallTransferPairing

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
  {s left d v M : ℝ} {f : CellL2}
  (W : ReverseClampedEvolution φ hφ s (affineWall T left v)
    (ContinuousMap.const (TimeInterval T) d) v 0 M f)

/-- The reflected weighted curvature is the ACTUAL second derivative of the
same weighted physical path, not an independently chosen time representative. -/
theorem reverse_physical_weighted_curvature_ae (β : ℝ) :
    let θ := projIcc 0 T.val T.property
    let Z₀ := timeReflection T.val (timeExtend W.ageCurvature)
    let Zβ := reversePhysicalWeightedCurvature W β
    ∀ᵐ r ∂timeMeasure T,Zβ r=
      cellExp β (Z₀ r)+(2*β) • cellExp β (cellVolterra (Z₀ r))+
        β^2 • cellExp β (W.physicalPath (θ r)) := by
  intro θ Z₀ Zβ
  let Za := reverseWeightCurvature W (cellExpC β)
    (β • cellExpC β) (β^2 • cellExpC β)
  have hβ := time_slab_reflect_ae
    (reverse_weight_curvature_ae W (cellExpC β) (β • cellExpC β) (β^2 • cellExpC β))
  have h₀ := time_slab_reflect_ae (time_extend_restrict W.ageCurvature)
  filter_upwards [hβ,h₀,
    ae_restrict_of_ae (μ := volume) (s := Ioc (0:ℝ) T.val) (time_reflection_ae T.val Za),
    ae_restrict_of_ae (μ := volume) (s := Ioc (0:ℝ) T.val) (time_reflection_ae T.val (timeExtend W.ageCurvature)),
    ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := T.val))]
      with r hβr h₀r hZβ hZ₀ hr
  change Zβ r=Za (T.val-r) at hZβ
  change Z₀ r=timeExtend W.ageCurvature (T.val-r) at hZ₀
  rw [hZβ,hβr,hZ₀,h₀r,physical_reverse_age_slice W r ⟨hr.1.le,hr.2⟩]
  simp only [reverseWeightCurvatureProfile,cellExp,mulC_smul,smul_smul]

/-- Normalized value, first derivative and reflected second derivative form
one true double-zero-trace jet on a single full-measure physical-time set. -/
theorem reverse_normalized_physical_jet (β offset : ℝ) :
    let θ := projIcc 0 T.val T.property
    let Z₀ := timeReflection T.val (timeExtend W.ageCurvature)
    let p := fun r => cellExp β (W.physicalPath (θ r))
    let dp := fun r => cellExp β (cellVolterra (Z₀ r))+β • p r
    let Zβ := reversePhysicalWeightedCurvature W β
    ∀ᵐ r ∂timeMeasure T,CellZeroTraceJet
      (Real.exp (-offset) • p r) (Real.exp (-offset) • dp r)
      (Real.exp (-offset) • Zβ r) := by
  intro θ Z₀ p dp Zβ
  filter_upwards [chronological_reverse_jet W,
    reverse_physical_weighted_curvature_ae W β] with r hr hZ
  have H := exp_zero_trace_jet hr β
  change CellZeroTraceJet (p r) (dp r) _ at H
  rw [← hZ] at H
  exact ⟨wall_zero_trace_derivative_smul H.1 (Real.exp (-offset)),
    wall_zero_trace_derivative_smul H.2 (Real.exp (-offset))⟩

end KS.Stability
