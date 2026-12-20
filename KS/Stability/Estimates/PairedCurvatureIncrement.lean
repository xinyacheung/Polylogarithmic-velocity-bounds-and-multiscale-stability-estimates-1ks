import KS.Stability.Clamped.PhysicalTimeDerivative
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- Each increment pairs against the cutoff test in its own clamped domain.
The last term retains the full variation of the physical transfer, including
the two moving coordinate maps. -/
theorem paired_curvature_increment (M₀ M₁ : CellL2 →L[ℝ] CellL2)
    (u₀ u₁ v₀ v₁ p q : CellL2)
    (hp : M₀ u₀=curvatureReconstruct p)
    (hq : (ContinuousLinearMap.adjoint M₁) v₁=curvatureReconstruct q) :
    inner ℝ (M₁ u₁) v₁-inner ℝ (M₀ u₀) v₀ =
      inner ℝ (cellResolventD2 (u₁-u₀)) q+
      inner ℝ (cellResolventD2 (v₁-v₀)) p+inner ℝ ((M₁-M₀) u₀) v₁ := by
  have H : inner ℝ (M₁ (u₁-u₀)) v₁ = inner ℝ (cellResolventD2 (u₁-u₀)) q := by
    rw [← ContinuousLinearMap.adjoint_inner_right,hq]
    exact ContinuousLinearMap.adjoint_inner_right _ _ _
  have K : inner ℝ (M₀ u₀) (v₁-v₀)=inner ℝ (cellResolventD2 (v₁-v₀)) p := by
    rw [real_inner_comm (v₁-v₀),hp]
    exact ContinuousLinearMap.adjoint_inner_right _ _ _
  rw [← H,← K,map_sub,inner_sub_left,inner_sub_right,sub_apply,inner_sub_left]
  ring

theorem clamped_energy_increment (u v p q : CellL2)
    (hu : u=curvatureReconstruct p) (hv : v=curvatureReconstruct q) :
    ‖v‖^2-‖u‖^2=inner ℝ (cellResolventD2 (v-u)) (q+p) := by
  have H : inner ℝ (v-u) (v+u)=inner ℝ (cellResolventD2 (v-u)) (q+p) := by
    conv_lhs => rhs; rw [hv,hu,← map_add]
    exact ContinuousLinearMap.adjoint_inner_right _ _ _
  rw [inner_sub_left,inner_add_right,inner_add_right,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,real_inner_comm u v] at H
  linarith only [H]
end KS.Stability
