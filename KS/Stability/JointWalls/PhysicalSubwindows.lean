import KS.Stability.JointWalls.CanonicalSteps
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Each local operator uses exactly its fine-grid cell, including the
shared input from the preceding window. -/
theorem joint_wall_actual_subwindow {n k : ℕ} (S : Fin n → WallOp)
    (node : Fin (k+1) → Fin (n+1)) (ix : Fin k → Fin n)
    (sub : ∀ i,node i.castSucc=(ix i).castSucc ∧ node i.succ=(ix i).succ)
    (i : Fin (k+1)) (x : CellL2) :
    wallForwardNodes (fun r => S (ix r)) i (wallForwardNodes S (node 0) x)=wallForwardNodes S (node i) x := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    change S (ix i) (wallForwardNodes (fun r => S (ix r)) i.castSucc (wallForwardNodes S (node 0) x))=_
    rw [ih,(sub i).1,(sub i).2]
    rfl
/-- Regroup one fixed physical child partition into its complete windows
and one actual terminal fragment. This holds for repeated time nodes too. -/
theorem joint_wall_actual_grouped_chain {n k z : ℕ} (S : Fin n → WallOp)
    (t : Fin (k+1) → Fin (n+1)) (start : t 0=0) (m : Fin k → ℕ)
    (node : (j : Fin k) → Fin (m j+1) → Fin (n+1)) (ix : (j : Fin k) → Fin (m j) → Fin n)
    (sub : ∀ j i,node j i.castSucc=(ix j i).castSucc ∧ node j i.succ=(ix j i).succ)
    (edges : ∀ j,node j 0=t j.castSucc ∧ node j (Fin.last (m j))=t j.succ)
    (tail : Fin (z+1) → Fin (n+1)) (iy : Fin z → Fin n)
    (subt : ∀ i,tail i.castSucc=(iy i).castSucc ∧ tail i.succ=(iy i).succ)
    (ends : tail 0=t (Fin.last k) ∧ tail (Fin.last z)=Fin.last n) :
    let full := fun j => wallForwardNodes (fun r => S (ix j r)) (Fin.last (m j))
    let final := wallForwardNodes (fun r => S (iy r)) (Fin.last z)
    wallForwardNodes S (Fin.last n)=final.comp (wallForwardNodes full (Fin.last k)) := by
  intro full final
  apply ContinuousLinearMap.ext
  intro x
  have H (i : Fin (k+1)) : wallForwardNodes full i x=wallForwardNodes S (t i) x := by
    induction i using Fin.induction with
    | zero => rw [start];rfl
    | succ i ih =>
      change full i (wallForwardNodes full i.castSucc x)=_
      rw [ih]
      have h := joint_wall_actual_subwindow S (node i) (ix i) (sub i) (Fin.last (m i)) x
      rw [(edges i).1,(edges i).2] at h
      exact h
  change _=final (wallForwardNodes full (Fin.last k) x)
  rw [H]
  have h := joint_wall_actual_subwindow S tail iy subt (Fin.last z) x
  rw [ends.1,ends.2] at h
  exact h.symm
theorem joint_wall_contiguous_nodes {n : ℕ} (a b : Fin (n+1)) (h : a≤b) :
    ∃ node : Fin (b.val-a.val+1) → Fin (n+1),∃ ix : Fin (b.val-a.val) → Fin n,
      node 0=a ∧ node (Fin.last (b.val-a.val))=b ∧ ∀ i,node i.castSucc=(ix i).castSucc ∧ node i.succ=(ix i).succ := by
  have le : a.val≤b.val := h
  let node := fun j : Fin (b.val-a.val+1) => (⟨a.val+j.val,by omega⟩ : Fin (n+1))
  let ix := fun j : Fin (b.val-a.val) => (⟨a.val+j.val,by omega⟩ : Fin n)
  exact ⟨node,ix,Fin.ext (Nat.add_zero _),Fin.ext (by change a.val+(b.val-a.val)=b.val;omega),fun i => ⟨rfl,Fin.ext (by change a.val+(i.val+1)=a.val+i.val+1;omega)⟩⟩

end KS.Stability