import KS.Stability.JointWalls.CanonicalCell
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
noncomputable def wallForwardNodes {n : ℕ} (S : Fin n → WallOp) : Fin (n+1) → WallOp :=
  Fin.induction (motive := fun _ => WallOp) (ContinuousLinearMap.id ℝ CellL2) (fun i A => (S i).comp A)
noncomputable def wallReverseNodes {n : ℕ} (S : Fin n → WallOp) : Fin (n+1) → WallOp :=
  Fin.reverseInduction (motive := fun _ => WallOp) (ContinuousLinearMap.id ℝ CellL2)
    (fun i A => (ContinuousLinearMap.adjoint (S i)).comp A)
/-- Canonical prefixes and adjoint suffixes conserve a single pairing on
the actual layer. They are defined before either neighboring comparison. -/
theorem joint_wall_canonical_conservation {n : ℕ} (S : Fin n → WallOp) (x y : CellL2)
    (i : Fin (n+1)) :
    inner ℝ (wallForwardNodes S i x) (wallReverseNodes S i y)=
      inner ℝ x (wallReverseNodes S 0 y) := by
  induction i using Fin.induction with
  | zero => simp [wallForwardNodes]
  | succ i ih =>
    change inner ℝ (S i (wallForwardNodes S i.castSucc x)) (wallReverseNodes S i.succ y)=_
    rw [←ContinuousLinearMap.adjoint_inner_right]
    change inner ℝ (wallForwardNodes S i.castSucc x)
      ((ContinuousLinearMap.adjoint (S i)).comp (wallReverseNodes S i.succ) y)=_
    simpa only [wallReverseNodes,Fin.reverseInduction_castSucc] using ih

variable {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
noncomputable def jointCanonicalLeaf {s : ℝ} {T : ℝ≥0} {Mc Mm : ℝ}
    (A : CanonicalWallCell φ hφ s T Mc) (B : CanonicalWallCell φ hφ s T Mm)
    (x y : CellL2) : JointWallLeaf φ hφ Mc Mm :=
  ⟨s,T,A.l,A.d,A.v,A.e,B.l,B.d,B.v,B.e,x,y,A.W x,B.V y⟩
/-- Every neighboring pair reuses its two entries of the layer-indexed
canonical cell array. Shared intermediate layers thus carry literally
the same entire forward linear map for all comparisons. -/
theorem joint_wall_canonical_steps {m n : ℕ} (time : Fin (n+1) → ℝ) (T : Fin n → ℝ≥0)
    (M : Fin m → ℝ)
    (U : (j : Fin m) → (i : Fin n) → CanonicalWallCell φ hφ (time i.castSucc) (T i) (M j))
    (jc jm : Fin m) (x y : CellL2) :
    let F := wallForwardNodes (fun i => (U jc i).S)
    let G := wallReverseNodes (fun i => (U jm i).S)
    let leaf := fun i : Fin n => jointCanonicalLeaf (U jc i) (U jm i) (F i.castSucc x) (G i.succ y)
    ∀ i,
      (leaf i).start=time i.castSucc ∧ (leaf i).duration=T i ∧
      (leaf i).lc=(U jc i).l ∧ (leaf i).dc=(U jc i).d ∧ (leaf i).vc=(U jc i).v ∧ (leaf i).ec=(U jc i).e ∧
      (leaf i).lm=(U jm i).l ∧ (leaf i).dm=(U jm i).d ∧ (leaf i).vm=(U jm i).v ∧ (leaf i).em=(U jm i).e ∧
      (leaf i).f=F i.castSucc x ∧ (leaf i).W.path (terminalTime (leaf i).duration)=F i.succ x ∧
      (leaf i).V.physicalPath (initialTime (leaf i).duration)=G i.castSucc y ∧ (leaf i).g=G i.succ y := by
  intro F G leaf i
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,rfl⟩
  · simpa only [leaf,jointCanonicalLeaf,F,wallForwardNodes,Fin.induction_succ,ContinuousLinearMap.comp_apply] using
      (U jc i).forward (F i.castSucc x)
  · simpa only [leaf,jointCanonicalLeaf,G,wallReverseNodes,Fin.reverseInduction_castSucc,ContinuousLinearMap.comp_apply] using
      (U jm i).reverse (G i.succ y)
end KS.Stability