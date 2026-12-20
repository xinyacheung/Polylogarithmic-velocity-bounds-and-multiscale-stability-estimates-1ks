import KS.Stability.JointWalls.PhysicalChildSlices
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Child induction data live on complete subintervals of one fixed fine
path with a common new observation. The final bound uses its true duration. -/
def JointWallChildSlices {n : ℕ} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (S : Fin n → WallOp) (t : Fin (n+1) → ℝ) (B : ℝ → C(ℝ,ℝ)) (L D : ℝ → ℝ)
    (v α d rate rough h : ℝ) : Prop :=
  ∃ (j : PhysicalFiniteHeightLayer φ hφ) (z : ℕ) (cut : Fin (z+1) → Fin (n+1)),
    let b := t (Fin.last n)
    let e := cut (Fin.last z)
    let W := fun i => ancestorPhysical (B (t i)) (L (t i)) (D (t i))+
       ancestorPhysical (jointWallPhysicalAncestor (fun _ : Fin 1 => j) (t i)) (L (t i)) (D (t i))
    cut 0=0 ∧ Monotone cut ∧ j.θ=v^(-(2/3+α)) ∧ j.age≤v^d ∧ (j.L:ℝ)≤v ∧
    b-t e≤h ∧ (∀ i : Fin z,let p := cut i.castSucc;let q := cut i.succ
      t q-t p=h ∧ ‖jointWallConjugatedFlow (W p) (W q) (jointWallSlice S p q)‖≤Real.exp (rate*(t q-t p))) ∧
    ‖jointWallConjugatedFlow (W e) (W (Fin.last n)) (jointWallSlice S e (Fin.last n))‖≤Real.exp (rough*(b-t e))

theorem joint_wall_child_slices_price {n : ℕ} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} (S : Fin n → WallOp)
    (t : Fin (n+1) → ℝ) (B : ℝ → C(ℝ,ℝ)) (L D : ℝ → ℝ) (v α d rate rough h : ℝ)
    (V : 0<v) (hr : 0≤rate) (hq : 0≤rough) (ord : Monotone t)
    (child : JointWallChildSlices (φ:=φ) (hφ:=hφ) S t B L D v α d rate rough h) :
    let a := t 0
    let b := t (Fin.last n)
    let A := fun s => ancestorPhysical (B s) (L s) (D s)
    ‖jointWallConjugatedFlow (A a) (A b) (wallForwardNodes S (Fin.last n))‖≤
      Real.exp (rate*(b-a)+v^(d+4/3-α)/4+rough*h) := by
  obtain ⟨j,z,cut,start,cord,θ,age,cap,hrem,sub,tail⟩ := child
  exact joint_wall_actual_child_price j S t cut start cord ord B L D v α d rate rough h V θ age cap hr hq hrem
    (fun i => (sub i).2) tail
end KS.Stability