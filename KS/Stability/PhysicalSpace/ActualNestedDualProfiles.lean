import KS.Stability.Estimates.NestedDualRows

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
set_option maxHeartbeats 300000
namespace KS.Stability

/-- Seven time profiles entering the complete dual shell, with genuine
Bochner L² qualification. No operator-norm continuity of wall transfer is used. -/
structure NestedDualProfiles (T : ℝ≥0) where
  p : ℝ → CellL2
  p1 : ℝ → CellL2
  p2 : ℝ → CellL2
  q : ℝ → CellL2
  q1 : ℝ → CellL2
  q2 : ℝ → CellL2
  bp : ℝ → CellL2
  p_memLp : MemLp p 2 (timeMeasure T)
  p1_memLp : MemLp p1 2 (timeMeasure T)
  p2_memLp : MemLp p2 2 (timeMeasure T)
  q_memLp : MemLp q 2 (timeMeasure T)
  q1_memLp : MemLp q1 2 (timeMeasure T)
  q2_memLp : MemLp q2 2 (timeMeasure T)
  bp_memLp : MemLp bp 2 (timeMeasure T)

noncomputable def nestedInverseWidthPower {T : ℝ≥0} (D : NestedWallFamily T)
    (n : ℕ) : C(TimeInterval T,ℝ) :=
  ⟨fun t => (D.childWidth t)⁻¹^n,(D.childWidth.continuous.inv₀ (fun t => (D.child_pos t).ne')).pow n⟩

/-- Actual forward curvature and actual chronological reverse curvature
are evaluated at the same physical time before transfer. -/
noncomputable def actualNestedDualProfiles
    {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {s : ℝ}
    (D : NestedWallFamily T) {vc ec MU vm em MQ : ℝ} {f g : CellL2}
    (W : ClampedEvolution φ hφ s D.childLeft D.childWidth vc ec MU f)
    (V : ReverseClampedEvolution φ hφ s D.motherLeft D.motherWidth vm em MQ g)
    (bc : C(TimeInterval T,CellCoeffs)) : NestedDualProfiles T where
  p r := W.path (projIcc 0 T.val T.property r)
  p1 r := cellVolterra (W.curvature r)
  p2 := W.curvature
  q r := D.reverse (projIcc 0 T.val T.property r)
    (V.physicalPath (projIcc 0 T.val T.property r))
  q1 r := D.reverseRatio (projIcc 0 T.val T.property r) •
    D.reverse (projIcc 0 T.val T.property r)
      (cellVolterra (timeReflection T.val (timeExtend V.ageCurvature) r))
  q2 r := (D.reverseRatio (projIcc 0 T.val T.property r))^2 •
    D.reverse (projIcc 0 T.val T.property r)
      (timeReflection T.val (timeExtend V.ageCurvature) r)
  bp r := cellMultiplication (bc (projIcc 0 T.val T.property r))
    (W.path (projIcc 0 T.val T.property r))
  p_memLp := actual_clamped_path_memLp W
  p1_memLp := time_volterra_memLp _ (Lp.memLp W.curvature)
  p2_memLp := Lp.memLp W.curvature
  q_memLp := D.reverse_memLp _ (reverse_physical_path_memLp V)
  q1_memLp := by
    have H0 : MemLp (fun r => timeReflection T.val (timeExtend V.ageCurvature) r)
        2 (timeMeasure T) := reverse_physical_curvature_memLp V
    have H1 := time_volterra_memLp _ H0
    have H2 := D.reverse_memLp _ H1
    exact time_scalar_memLp D.reverseRatio _ H2
  q2_memLp := by
    have H0 : MemLp (fun r => timeReflection T.val (timeExtend V.ageCurvature) r)
        2 (timeMeasure T) := reverse_physical_curvature_memLp V
    have H1 := D.reverse_memLp _ H0
    have H2 := time_scalar_memLp D.reverseRatio _ H1
    have H3 := time_scalar_memLp D.reverseRatio _ H2
    simpa only [smul_smul,pow_two] using H3
  bp_memLp := time_multiplier_memLp bc _ (actual_clamped_path_memLp W)

namespace NestedDualProfiles
variable {T : ℝ≥0} (P : NestedDualProfiles T) (D : NestedWallFamily T)

noncomputable def energyRow : ℝ → SpatialTestCoefficients →L[ℝ] ℝ :=
  nestedEnergyRow P.p P.q

noncomputable def shellRow : ℝ → SpatialTestCoefficients →L[ℝ] ℝ :=
  nestedShellRow (nestedInverseWidthPower D 2) (nestedInverseWidthPower D 4)
    P.p P.p1 P.p2 P.q P.q1 P.q2 P.bp

theorem rows_integrable : DualIntegrable P.energyRow (timeMeasure T) ∧
    DualIntegrable (P.shellRow D) (timeMeasure T) :=
  nested_dual_rows_integrable _ _ _ _ _ _ _ _ _ P.p_memLp P.p1_memLp P.p2_memLp
    P.q_memLp P.q1_memLp P.q2_memLp P.bp_memLp

end NestedDualProfiles

theorem actual_nested_dual_rows_integrable
    {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {s : ℝ}
    (D : NestedWallFamily T) {vc ec MU vm em MQ : ℝ} {f g : CellL2}
    (W : ClampedEvolution φ hφ s D.childLeft D.childWidth vc ec MU f)
    (V : ReverseClampedEvolution φ hφ s D.motherLeft D.motherWidth vm em MQ g)
    (bc : C(TimeInterval T,CellCoeffs)) :
    let P := actualNestedDualProfiles D W V bc
    DualIntegrable P.energyRow (timeMeasure T) ∧ DualIntegrable (P.shellRow D) (timeMeasure T) :=
  (actualNestedDualProfiles D W V bc).rows_integrable D

end KS.Stability



