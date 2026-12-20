import KS.Stability.Clamped.CurvatureSlicesReconstruct

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology
namespace KS.Stability

noncomputable def cellVolterraRaw : C(ℝ,ℝ) →ₗ[ℝ] CellL2 :=
  cellRestrict.comp primitiveC

theorem volterra_raw_bound (q : C(ℝ,ℝ)) :
    ‖cellVolterraRaw q‖ ≤ 1*‖cellRestrict q‖ := by
  have hn (a : C(ℝ,ℝ)) : ‖cellRestrict a‖^2=∫ y in (0:ℝ)..1,(a y)^2 := by
    rw [← real_inner_self_eq_norm_sq,
      cell_inner_from_reps (cell_restrict_ae a).symm (cell_restrict_ae a).symm]
    simp only [sq]
  have H := intervalIntegral.integral_mono_on (μ := volume) (a := (0:ℝ)) (b := 1)
    zero_le_one (((primitiveC q).continuous.pow 2).intervalIntegrable ..)
    (g := fun _ => ∫ y in (0:ℝ)..1,(q y)^2) (continuous_const.intervalIntegrable ..)
    (fun y hy => primitive_square q.continuous hy)
  have hs : ‖cellVolterraRaw q‖^2 ≤ ‖cellRestrict q‖^2 := by
    change ‖cellRestrict (primitiveC q)‖^2 ≤ _
    rw [hn,hn]
    simpa only [intervalIntegral.integral_const,sub_zero,one_smul,Pi.pow_apply] using H
  rw [one_mul]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

/-- Bounded extension of the genuine left Volterra primitive on the cell. -/
noncomputable def cellVolterra : CellL2 →L[ℝ] CellL2 :=
  cellVolterraRaw.extendOfNorm cellRestrict

theorem volterra_on_continuous (q : C(ℝ,ℝ)) :
    cellVolterra (cellRestrict q)=cellRestrict (primitiveC q) :=
  LinearMap.extendOfNorm_eq cell_restrict_dense ⟨1,volterra_raw_bound⟩ q

theorem volterra_bound (z : CellL2) : ‖cellVolterra z‖ ≤ ‖z‖ := by
  simpa only [one_mul,cellVolterra] using LinearMap.norm_extendOfNorm_apply_le
    (f := cellVolterraRaw) cell_restrict_dense 1 volterra_raw_bound z

end KS.Stability
