import KS.Stability.Clamped.FixedWeightEnergy
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
abbrev SpatialTestCoefficients := Fin 3 → CellCoeffs
noncomputable def spatialTestPair (i : Fin 3) (x y : CellL2) :
    SpatialTestCoefficients →L[ℝ] ℝ :=
  (innerSL ℝ x).comp ((ContinuousLinearMap.apply ℝ CellL2 y).comp
    (cellMultiplication.comp (ContinuousLinearMap.proj i)))
theorem spatial_test_pair_bound (i : Fin 3) (x y : CellL2) :
    ‖spatialTestPair i x y‖≤‖x‖*‖y‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro c
  change ‖inner ℝ x (cellMultiplication (c i) y)‖≤_
  have h := (norm_inner_le_norm (𝕜 := ℝ) x (cellMultiplication (c i) y)).trans
    (mul_le_mul_of_nonneg_left (cell_product_bound (c i) y) (norm_nonneg x))
  exact h.trans (by
    have H := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (norm_le_pi_norm c i) (norm_nonneg y)) (norm_nonneg x)
    linarith only [H])
abbrev DualIntegrable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (g : ℝ → X →L[ℝ] ℝ) (μ : Measure ℝ) := Integrable g μ
theorem spatial_test_pair_integrable {μ : Measure ℝ} (i : Fin 3) (x y : ℝ → CellL2)
    (hx : MemLp x 2 μ) (hy : MemLp y 2 μ) :
    DualIntegrable (fun r => spatialTestPair i (x r) (y r)) μ := by
  have hc : Continuous (fun z : CellL2 × CellL2 => spatialTestPair i z.1 z.2) := by
    unfold spatialTestPair
    fun_prop
  have hi := memLp_one_iff_integrable.mp (hx.norm.fun_mul (r := 1) hy.norm)
  apply hi.mono' (hc.comp_aestronglyMeasurable₂ hx.aestronglyMeasurable hy.aestronglyMeasurable)
  exact Eventually.of_forall (fun r => spatial_test_pair_bound i (x r) (y r))
noncomputable def spatialTestRestrict (q dq ddq : C(ℝ,ℝ)) : SpatialTestCoefficients :=
  ![q.comp ⟨Subtype.val,continuous_subtype_val⟩,dq.comp ⟨Subtype.val,continuous_subtype_val⟩,
    ddq.comp ⟨Subtype.val,continuous_subtype_val⟩]
end KS.Stability