import KS.Stability.JointWalls.RootRefinement
import KS.Stability.JointWalls.RootPrefixEntrance
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- If the entire tube ends during the entrance stage, its uniform
price uses the actual stationary clamped root and requires no stopped
children or first ancestry layer. -/
theorem joint_wall_root_short_window {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {a R u M d J : ℝ} {H : ℝ≥0} (ha : 0<a) (hR : 0<R) (hM : 1≤M) (hJ : 0≤J)
    (amp : ∀ s∈Icc a (a+H.val),∀ x∈Icc (-3*R) (-3*R+6*R),|physicalKSHeightSlope φ hφ s x-u|≤M)
    (duration : H.val≤J*M^(d+2)) :
    JointWallRootGridPrice φ hφ a H R (Real.exp (129/2*J*M^(d+10/3))) := by
  let j : Fin 2 → TimeInterval H := Fin.cases (initialTime H) (fun _=>terminalTime H)
  let T : Fin 1 → ℝ≥0 := fun _=>H
  let t := fun i=>a+(j i).val
  have j0 : j 0=initialTime H := rfl
  have j1 : j (Fin.last 1)=terminalTime H := rfl
  have zero : t 0=a := add_zero a
  have one : t (Fin.last 1)=a+H.val := rfl
  have clock (i : Fin 1) : (j i.castSucc).val+(T i).val=(j i.succ).val := by
    fin_cases i
    exact zero_add _
  obtain ⟨L,U,static⟩ := joint_wall_root_static_cells (φ:=φ) (hφ:=hφ) ha (-3*R) (6*R)
    (mul_pos (by norm_num) hR) j T clock
  refine ⟨1,j,T,L,U,j0,j1,clock,static,?_⟩
  have path (i : Fin 1) : t i.castSucc+(T i).val=t i.succ := by dsimp only [t];rw [add_assoc,clock]
  have ord : Monotone t := Fin.monotone_iff_le_succ.mpr (fun i=>(le_add_of_nonneg_right (T i).property).trans (path i).le)
  exact joint_wall_root_prefix_entrance t T U (-3*R) (6*R) u M d J (Fin.last 1)
    (mul_pos (by norm_num) hR) (zero.symm ▸ ha) ord path static hM hJ
    (by simpa only [zero,one] using amp) (by simpa only [zero,one,add_sub_cancel_left] using duration)
end KS.Stability