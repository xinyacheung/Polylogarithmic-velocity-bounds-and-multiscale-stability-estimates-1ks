import KS.Stability.JointWalls.PhysicalRootExit
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
private theorem root_conjugated_identity (B : C(ℝ,ℝ)) :
    jointWallConjugatedFlow B B (ContinuousLinearMap.id ℝ CellL2)=ContinuousLinearMap.id ℝ CellL2 := by
  apply ContinuousLinearMap.ext
  intro f
  change ancestorExp (-B) (ancestorExp B f)=f
  simpa only [neg_neg] using ancestor_exp_inverse (-B) f

/-- At the root, remove its single ancestry layer at the last complete
window, before traversing the final fragment. This uses just one layer
storage and leaves the fragment entirely unweighted. -/
theorem joint_wall_root_raw_fragment {n z : ℕ} {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) (S : Fin n → WallOp) (t : Fin (n+1) → ℝ)
    (cut : Fin (z+1) → Fin (n+1)) (start : cut 0=0) (cord : Monotone cut) (ord : Monotone t)
    (L D : ℝ → ℝ) (M α d r rough h : ℝ) (vpos : 0<M) (hθ : j.θ=M^(-(2/3+α)))
    (age : j.age≤M^d) (cap : (j.L:ℝ)≤M) (hr : 0≤r) (hq : 0≤rough) :
    let a := t 0
    let b := t (Fin.last n)
    let W := fun i=>ancestorPhysical (jointWallPhysicalAncestor (fun _ : Fin 1 => j) (t i)) (L (t i)) (D (t i))
    let e := cut (Fin.last z)
    b-t e≤h →
    (∀ i : Fin z,let p:=cut i.castSucc;let q:=cut i.succ
      ‖jointWallConjugatedFlow (W p) (W q) (jointWallSlice S p q)‖≤Real.exp (r*(t q-t p))) →
    ‖jointWallSlice S e (Fin.last n)‖≤Real.exp (rough*(b-t e)) →
    ‖wallForwardNodes S (Fin.last n)‖≤Real.exp (r*(b-a)+M^(d+4/3-α)/4+rough*h) := by
  intro a b W e short full tail
  let ops := fun i : Fin z=>jointWallSlice S (cut i.castSucc) (cut i.succ)
  let rest := jointWallSlice S e (Fin.last n)
  let I := ContinuousLinearMap.id ℝ CellL2
  have ones : ‖I‖≤1 := ContinuousLinearMap.norm_id_le
  have H := joint_wall_physical_child_windows j (fun i=>t (cut i)) (t e) (fun _=>0) 0 L D ops I
    M α d r 0 0 vpos hθ age cap (ord.comp cord) le_rfl hr
  have fullPrice := H (by simpa only [zero_add] using full) (by
    simp only [zero_add,zero_mul,Real.exp_zero]
    change ‖jointWallConjugatedFlow (W e) (W e) (ContinuousLinearMap.id ℝ CellL2)‖≤1
    rw [root_conjugated_identity]
    exact ones)
  simp only [joint_wall_zero_conjugation,I,ContinuousLinearMap.id_comp,start,zero_mul,add_zero] at fullPrice
  have joined := joint_wall_slices_factor S cut start cord
  change _=rest.comp (wallForwardNodes ops (Fin.last z)) at joined
  rw [joined]
  apply ((rest.opNorm_comp_le _).trans (mul_le_mul tail fullPrice (norm_nonneg _) (Real.exp_pos _).le)).trans
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have time := ord (Fin.le_last e)
  dsimp only [b,a] at *
  linarith only [mul_le_mul_of_nonneg_left short hq,mul_le_mul_of_nonneg_left time hr]
end KS.Stability