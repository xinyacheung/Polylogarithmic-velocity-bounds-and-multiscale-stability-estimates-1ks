import KS.Stability.JointWalls.PhysicalSubwindows
import KS.Stability.JointWalls.PhysicalChildWindows
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The subwindow contains precisely the original fine cells indexed by
[start,finish); its operators are never reconstructed on a new mesh. -/
noncomputable def jointWallSlice {n : ℕ} (S : Fin n → WallOp) (a b : Fin (n+1)) : WallOp :=
  wallForwardNodes (fun r : Fin (b.val-a.val) => S ⟨a.val+r.val,by omega⟩) (Fin.last (b.val-a.val))
theorem joint_wall_slice_prefix {n : ℕ} (S : Fin n → WallOp) (a b : Fin (n+1)) (h : a≤b) (x : CellL2) :
    jointWallSlice S a b (wallForwardNodes S a x)=wallForwardNodes S b x := by
  have le : a.val≤b.val := h
  let node := fun r : Fin (b.val-a.val+1) => (⟨a.val+r.val,by omega⟩ : Fin (n+1))
  let ix := fun r : Fin (b.val-a.val) => (⟨a.val+r.val,by omega⟩ : Fin n)
  have st : node 0=a := Fin.ext (Nat.add_zero _)
  have en : node (Fin.last (b.val-a.val))=b := Fin.ext (by change a.val+(b.val-a.val)=b.val;omega)
  have eqn := joint_wall_actual_subwindow S node ix (fun r => ⟨rfl,Fin.ext (by change a.val+(r.val+1)=a.val+r.val+1;omega)⟩) (Fin.last (b.val-a.val)) x
  rw [st,en] at eqn
  exact eqn

theorem joint_wall_slices_factor {n z : ℕ} (S : Fin n → WallOp) (cut : Fin (z+1) → Fin (n+1))
    (start : cut 0=0) (ord : Monotone cut) :
    let full := fun i : Fin z => jointWallSlice S (cut i.castSucc) (cut i.succ)
    let tail := jointWallSlice S (cut (Fin.last z)) (Fin.last n)
    wallForwardNodes S (Fin.last n)=tail.comp (wallForwardNodes full (Fin.last z)) := by
  intro full tail
  apply ContinuousLinearMap.ext
  intro x
  have seg (i : Fin (z+1)) : wallForwardNodes full i x=wallForwardNodes S (cut i) x := by
    induction i using Fin.induction with
    | zero => rw [start];rfl
    | succ i ih =>
      change full i (wallForwardNodes full i.castSucc x)=_
      rw [ih]
      exact joint_wall_slice_prefix S _ _ (ord (Fin.castSucc_le_succ i)) x
  change _=tail (wallForwardNodes full (Fin.last z) x)
  rw [seg]
  exact (joint_wall_slice_prefix S _ _ (Fin.le_last _) x).symm

/-- On one real child path obtain the inherited norm directly from its
own complete subwindows and its single incomplete terminal fragment. -/
theorem joint_wall_actual_child_price {n z : ℕ} {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) (S : Fin n → WallOp) (t : Fin (n+1) → ℝ)
    (cut : Fin (z+1) → Fin (n+1)) (start : cut 0=0) (cord : Monotone cut) (ord : Monotone t)
    (B : ℝ → C(ℝ,ℝ)) (L D : ℝ → ℝ) (V α d rate rough h : ℝ)
    (vpos : 0<V) (hθ : j.θ=V^(-(2/3+α))) (age : j.age≤V^d) (cap : (j.L:ℝ)≤V)
    (hr : 0≤rate) (hq : 0≤rough) :
    let a := t 0
    let b := t (Fin.last n)
    let A := fun s => ancestorPhysical (B s) (L s) (D s)
    let ext := fun s => ancestorPhysical (jointWallPhysicalAncestor (fun _ : Fin 1 => j) s) (L s) (D s)
    let W := fun s => A (t s)+ext (t s)
    let e := cut (Fin.last z)
    b-t e≤h →
    (∀ i : Fin z,let p := cut i.castSucc;let q := cut i.succ
      ‖jointWallConjugatedFlow (W p) (W q) (jointWallSlice S p q)‖≤Real.exp (rate*(t q-t p))) →
    ‖jointWallConjugatedFlow (W e) (W (Fin.last n)) (jointWallSlice S e (Fin.last n))‖≤Real.exp (rough*(b-t e)) →
    ‖jointWallConjugatedFlow (A a) (A b) (wallForwardNodes S (Fin.last n))‖≤
      Real.exp (rate*(b-a)+V^(d+4/3-α)/4+rough*h) := by
  intro a b A ext W e rem full tail
  let part := fun i : Fin z => jointWallSlice S (cut i.castSucc) (cut i.succ)
  let rest := jointWallSlice S e (Fin.last n)
  have F := joint_wall_physical_child_windows j (fun i => t (cut i)) b (fun i => A (t (cut i))) (A b) L D part rest
    V α d rate rough h vpos hθ age cap (ord.comp cord) (ord (Fin.le_last e)) hr full
    (tail.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left rem hq)))
  rw [start] at F
  have joined := joint_wall_slices_factor S cut start cord
  change wallForwardNodes S (Fin.last n)=rest.comp (wallForwardNodes part (Fin.last z)) at joined
  rw [joined]
  exact F
end KS.Stability