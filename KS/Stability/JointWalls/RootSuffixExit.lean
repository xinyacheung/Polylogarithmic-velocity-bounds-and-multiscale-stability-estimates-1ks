import KS.Stability.JointWalls.RootRawFragment
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
set_option maxHeartbeats 1600000 in
/-- The suffix after the entrance uses precisely the original operators
and physical times. The relative cuts here index only post-entrance cells. -/
theorem joint_wall_root_suffix_exit {n z : ℕ} {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) (S : Fin n → WallOp) (t : Fin (n+1) → ℝ)
    (ord : Monotone t) (enter : Fin (n+1)) (cut : Fin (z+1) → Fin (n-enter.val+1))
    (start : cut 0=0) (cord : Monotone cut) (L D : ℝ → ℝ) (M α d r rough h : ℝ)
    (vpos : 0<M) (hθ : j.θ=M^(-(2/3+α))) (age : j.age≤M^d) (cap : (j.L:ℝ)≤M) (hr : 0≤r) (hq : 0≤rough) :
    let k := n-enter.val
    let node := fun i : Fin (k+1)=>(⟨enter.val+i.val,by dsimp only [k] at i;omega⟩ : Fin (n+1))
    let P := fun i : Fin k=>S ⟨enter.val+i.val,by dsimp only [k] at i;omega⟩
    let clock := fun i=>t (node i)
    let e := cut (Fin.last z)
    let W := fun i=>ancestorPhysical (jointWallPhysicalAncestor (fun _ : Fin 1 => j) (clock i)) (L (clock i)) (D (clock i))
    t (Fin.last n)-clock e≤h →
    (∀ i : Fin z,let p:=cut i.castSucc;let q:=cut i.succ
      ‖jointWallConjugatedFlow (W p) (W q) (jointWallSlice P p q)‖≤Real.exp (r*(clock q-clock p))) →
    ‖jointWallSlice P e (Fin.last k)‖≤
        Real.exp (rough*(t (Fin.last n)-clock e)) →
    ‖jointWallSlice S enter (Fin.last n)‖≤Real.exp (r*(t (Fin.last n)-t enter)+M^(d+4/3-α)/4+rough*h) := by
  intro k node P clock e W tail full roughEnd
  have zero : clock 0=t enter := congrArg t (Fin.ext (Nat.add_zero _))
  have last : clock (Fin.last k)=t (Fin.last n) := by
    apply congrArg t
    apply Fin.ext
    change enter.val+(n-enter.val)=n
    omega
  have mono : Monotone clock := ord.comp (fun i j h=>by change enter.val+i.val≤enter.val+j.val;exact Nat.add_le_add_left h _)
  have pay := joint_wall_root_raw_fragment j P clock cut start cord mono L D M α d r rough h vpos hθ age cap hr hq
  dsimp only at pay
  have H := pay (by simpa only [last] using tail) full (by simpa only [last] using roughEnd)
  change ‖wallForwardNodes P (Fin.last k)‖≤_
  simpa only [last,zero] using H
end KS.Stability