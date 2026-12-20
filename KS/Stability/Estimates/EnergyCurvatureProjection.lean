import KS.Stability.PhysicalSpace.CurvatureTimeEquation
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
noncomputable def curvatureSpace : Submodule ℝ CellL2 :=
  (LinearMap.range cellResolventD2.toLinearMap).topologicalClosure
local instance : CompleteSpace curvatureSpace :=
  (LinearMap.range cellResolventD2.toLinearMap).isClosed_topologicalClosure.completeSpace_coe
noncomputable def curvatureProjection : CellL2 →L[ℝ] CellL2 := curvatureSpace.starProjection

theorem resolventD2_mem (x : CellL2) : cellResolventD2 x ∈ curvatureSpace :=
  (LinearMap.range cellResolventD2.toLinearMap).le_topologicalClosure ⟨x,rfl⟩

theorem curvature_projection_pair (x z : CellL2)
    (h : ∀ q : CellL2,inner ℝ x (cellResolvent q)=inner ℝ z (cellResolventD2 q)) :
    cellResolventD2 x = curvatureProjection z := by
  apply Eq.symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (resolventD2_mem x)
  intro w hw
  change w ∈ closure (range fun q => cellResolventD2 q) at hw
  refine closure_minimal ?_ (isClosed_eq (by fun_prop) continuous_const) hw
  rintro _ ⟨q,rfl⟩
  change inner ℝ (z-cellResolventD2 x) (cellResolventD2 q)=0
  rw [inner_sub_left,← h,resolvent_energy,resolvent_symmetric,sub_self]

theorem curvature_dual_integral (x : CellL2) (F : ℝ → CellL2) {t : ℝ} (ht : 0 ≤ t)
    (hi : IntervalIntegrable F volume 0 t)
    (h : ∀ q : CellL2,inner ℝ x (cellResolvent q)=∫ r in (0:ℝ)..t,inner ℝ (F r) (cellResolventD2 q)) :
    cellResolventD2 x = curvatureProjection (∫ r in (0:ℝ)..t,F r) := by
  apply curvature_projection_pair
  intro q
  rw [h,intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht,real_inner_comm (cellResolventD2 q),
    ← integral_inner (𝕜 := ℝ) hi.1 (cellResolventD2 q)]
  exact integral_congr_ae (Eventually.of_forall fun r => real_inner_comm _ _)

end KS.Stability