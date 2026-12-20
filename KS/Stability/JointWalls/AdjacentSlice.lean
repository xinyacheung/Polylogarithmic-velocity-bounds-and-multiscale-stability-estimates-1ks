import KS.Stability.JointWalls.PhysicalChildSlices
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- A slice between consecutive root nodes is the original canonical
cell, including its endpoint maps before any conjugation. -/
theorem joint_wall_adjacent_slice {n : ℕ} (S : Fin n → WallOp) (i : Fin n) :
    jointWallSlice S i.castSucc i.succ=S i := by
  let d:=i.succ.val-i.castSucc.val
  have one : d=1 := by change i.val+1-i.val=1;omega
  let first : Fin d := ⟨0,by omega⟩
  let A (r : Fin d) := S ⟨i.val+r.val,by dsimp only [d] at r;omega⟩
  have last : Fin.last d=first.succ := Fin.ext (by change d=0+1;omega)
  have st : first.castSucc=0 := Fin.ext rfl
  change wallForwardNodes A (Fin.last d)=S i
  rw [last]
  change (A first).comp (wallForwardNodes A first.castSucc)=S i
  rw [st]
  apply ContinuousLinearMap.ext
  intro f
  change S ⟨i.val+0,_⟩ f=S i f
  rfl
end KS.Stability