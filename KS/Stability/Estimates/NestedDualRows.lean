import KS.Stability.Estimates.SpatialTestPair
import KS.Stability.JointWalls.WallTransferActualJets

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

theorem spatial_test_pair_apply (i : Fin 3) (x y : CellL2)
    (c : SpatialTestCoefficients) :
    spatialTestPair i x y c=inner ℝ x (cellMultiplication (c i) y) := rfl

noncomputable def nestedEnergyRow (p q : ℝ → CellL2) (r : ℝ) :
    SpatialTestCoefficients →L[ℝ] ℝ := spatialTestPair 0 (q r) (p r)

/-- The complete fixed-reference five-slot shell as one continuous dual
row. The material input `bp` is the actual relative drift times p. -/
noncomputable def nestedShellRow {T : ℝ≥0} (a2 a4 : C(TimeInterval T,ℝ))
    (p p1 p2 q q1 q2 bp : ℝ → CellL2) (r : ℝ) :
    SpatialTestCoefficients →L[ℝ] ℝ :=
  let θ := projIcc 0 T.val T.property r
  (-2 : ℝ) • spatialTestPair 1 (a4 θ • p2 r) (q1 r)
    -spatialTestPair 2 (a4 θ • p2 r) (q r)
    +(2 : ℝ) • spatialTestPair 1 (a4 θ • q2 r) (p1 r)
    +spatialTestPair 2 (a4 θ • q2 r) (p r)
    +spatialTestPair 1 (a2 θ • p1 r) (q r)
    -spatialTestPair 1 (a2 θ • q1 r) (p r)
    +spatialTestPair 1 (q r) (bp r)

theorem nested_dual_rows_integrable {T : ℝ≥0}
    (a2 a4 : C(TimeInterval T,ℝ)) (p p1 p2 q q1 q2 bp : ℝ → CellL2)
    (hp : MemLp p 2 (timeMeasure T)) (hp1 : MemLp p1 2 (timeMeasure T))
    (hp2 : MemLp p2 2 (timeMeasure T)) (hq : MemLp q 2 (timeMeasure T))
    (hq1 : MemLp q1 2 (timeMeasure T)) (hq2 : MemLp q2 2 (timeMeasure T))
    (hbp : MemLp bp 2 (timeMeasure T)) :
    DualIntegrable (nestedEnergyRow p q) (timeMeasure T) ∧
    DualIntegrable (nestedShellRow a2 a4 p p1 p2 q q1 q2 bp) (timeMeasure T) := by
  have hp2a := time_scalar_memLp a4 p2 hp2
  have hq2a := time_scalar_memLp a4 q2 hq2
  have hp1a := time_scalar_memLp a2 p1 hp1
  have hq1a := time_scalar_memLp a2 q1 hq1
  have H1 := spatial_test_pair_integrable 1 _ q1 hp2a hq1
  have H2 := spatial_test_pair_integrable 2 _ q hp2a hq
  have H3 := spatial_test_pair_integrable 1 _ p1 hq2a hp1
  have H4 := spatial_test_pair_integrable 2 _ p hq2a hp
  have H5 := spatial_test_pair_integrable 1 _ q hp1a hq
  have H6 := spatial_test_pair_integrable 1 _ p hq1a hp
  have H7 := spatial_test_pair_integrable 1 q bp hq hbp
  exact ⟨spatial_test_pair_integrable 0 q p hq hp,
    ((((((H1.smul (-2 : ℝ)).sub H2).add (H3.smul (2 : ℝ))).add H4).add H5).sub H6).add H7⟩

theorem nested_shell_row_apply {T : ℝ≥0}
    (a2 a4 : C(TimeInterval T,ℝ)) (p p1 p2 q q1 q2 bp : ℝ → CellL2)
    (r : ℝ) (c : SpatialTestCoefficients) :
    let θ := projIcc 0 T.val T.property r
    nestedShellRow a2 a4 p p1 p2 q q1 q2 bp r c =
      -(a4 θ)*inner ℝ (p2 r)
        ((2 : ℝ) • cellMultiplication (c 1) (q1 r)+cellMultiplication (c 2) (q r))
      +(a4 θ)*inner ℝ
        ((2 : ℝ) • cellMultiplication (c 1) (p1 r)+cellMultiplication (c 2) (p r)) (q2 r)
      +(a2 θ)*(inner ℝ (p1 r) (cellMultiplication (c 1) (q r))-
        inner ℝ (cellMultiplication (c 1) (p r)) (q1 r))
      +inner ℝ (q r) (cellMultiplication (c 1) (bp r)) := by
  intro θ
  simp only [nestedShellRow,add_apply,sub_apply,
    smul_apply,smul_eq_mul,spatial_test_pair_apply,
    inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm (q2 r) (cellMultiplication (c 1) (p1 r)),
    real_inner_comm (q2 r) (cellMultiplication (c 2) (p r)),
    real_inner_comm (q1 r) (cellMultiplication (c 1) (p r))]
  ring

end KS.Stability
