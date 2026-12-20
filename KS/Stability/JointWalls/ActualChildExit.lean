import KS.Stability.JointWalls.ChildStorage
import KS.Stability.JointWalls.PhysicalEndpointMass
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- A new finite height layer is inserted once, across the entire child
operator. The inherited ancestor has no size restriction. -/
theorem joint_wall_actual_child_exit {φ : H1} {hφ} (j : PhysicalFiniteHeightLayer φ hφ)
    (Ba Bb : C(ℝ,ℝ)) (la da lb db a b V α D : ℝ) (S : WallOp) (vpos : 0<V)
    (hθ : j.θ=V^(-(2/3+α))) (age : j.age≤V^D) (speed : (j.L:ℝ)≤V) :
    let C₀ := ancestorPhysical (jointWallPhysicalAncestor (fun _ : Fin 1 => j) a) la da
    let C₁ := ancestorPhysical (jointWallPhysicalAncestor (fun _ : Fin 1 => j) b) lb db
    ‖jointWallConjugatedFlow Ba Bb S‖≤Real.exp (V^(D+4/3-α)/4)*
      ‖jointWallConjugatedFlow (Ba+C₀) (Bb+C₁) S‖ := by
  intro C₀ C₁
  apply joint_wall_added_layer_once
  · intro y _
    have H := (joint_wall_child_storage_scale j V α D vpos hθ age speed a (la+da*y)).1
    change 0≤∑ _ : Fin 1,j.observe 0 0 (la+da*y) a
    simpa only [Fin.sum_univ_one] using H
  · intro y _
    have H := (joint_wall_child_storage_scale j V α D vpos hθ age speed b (lb+db*y)).2
    change (∑ _ : Fin 1,j.observe 0 0 (lb+db*y) b)≤_
    simpa only [Fin.sum_univ_one] using H
end KS.Stability