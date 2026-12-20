import KS.Stability.JointWalls.PhysicalChildCriterion
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Genuine next-level operators are literally the conjugated child slices
on the parent fine mesh. Several near pairs may return the same child. -/
def JointWallChildLinks {n m : ℕ} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (S : Fin n → WallOp) (t : Fin (n+1) → ℝ) (B : ℝ → C(ℝ,ℝ)) (L D : ℝ → ℝ)
    (v α d rough h : ℝ) (next : Fin m → WallOp) : Prop :=
  ∃ (j : PhysicalFiniteHeightLayer φ hφ) (z : ℕ) (cut : Fin (z+1) → Fin (n+1)),
    let b := t (Fin.last n)
    let e := cut (Fin.last z)
    let W := fun i => ancestorPhysical (B (t i)) (L (t i)) (D (t i))+
       ancestorPhysical (jointWallPhysicalAncestor (fun _ : Fin 1 => j) (t i)) (L (t i)) (D (t i))
    cut 0=0 ∧ Monotone cut ∧ j.θ=v^(-(2/3+α)) ∧ j.age≤v^d ∧ (j.L:ℝ)≤v ∧
    b-t e≤h ∧ (∀ i : Fin z,let p := cut i.castSucc;let q := cut i.succ
      t q-t p=h ∧ ∃ c,jointWallConjugatedFlow (W p) (W q) (jointWallSlice S p q)=next c) ∧
    ‖jointWallConjugatedFlow (W e) (W (Fin.last n)) (jointWallSlice S e (Fin.last n))‖≤Real.exp (rough*(b-t e))

theorem joint_wall_child_links_consume {n m : ℕ} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (S : Fin n → WallOp) (t : Fin (n+1) → ℝ) (B : ℝ → C(ℝ,ℝ)) (L D : ℝ → ℝ)
    (v α d rate rough h : ℝ) (next : Fin m → WallOp)
    (links : JointWallChildLinks (φ:=φ) (hφ:=hφ) S t B L D v α d rough h next)
    (ih : ∀ c,‖next c‖≤Real.exp (rate*h)) :
    JointWallChildSlices (φ:=φ) (hφ:=hφ) S t B L D v α d rate rough h := by
  obtain ⟨j,z,cut,start,cord,θ,age,cap,hrem,sub,tail⟩ := links
  refine ⟨j,z,cut,start,cord,θ,age,cap,hrem,?_,tail⟩
  intro i
  obtain ⟨time,c,actual⟩ := sub i
  dsimp only at actual time ⊢
  exact ⟨time,by rw [actual,time];exact ih c⟩
end KS.Stability
