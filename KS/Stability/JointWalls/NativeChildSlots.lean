import KS.Stability.JointWalls.PhysicalChildLinks
import KS.Stability.PhysicalSpace.CurrentLayerOrder
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The receiving child appends the current layer in its chronological
order. Its true new weight is exactly the inherited weight plus that term. -/
theorem joint_wall_appended_ancestor {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (cur : PhysicalFiniteHeightLayer φ hφ) (s l d : ℝ) :
    let all := Fin.snoc (α:=fun _ => PhysicalFiniteHeightLayer φ hφ) j cur
    ancestorPhysical (jointWallPhysicalAncestor all s) l d=
      ancestorPhysical (jointWallPhysicalAncestor j s) l d+
        ancestorPhysical (jointWallPhysicalAncestor (fun _ : Fin 1 => cur) s) l d := by
  intro all
  apply ContinuousMap.ext
  intro y
  change (∑ i : Fin (n+1),(all i).observe 0 0 (l+d*y) s)=(∑ i,(j i).observe 0 0 (l+d*y) s)+(∑ _ : Fin 1,cur.observe 0 0 (l+d*y) s)
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_one]
  simp only [all,Fin.snoc_castSucc,Fin.snoc_last]

/-- At each complete window the next actual operator on the shared child
is formed using the chronological appended ancestor, not a surrogate norm. -/
theorem joint_wall_native_child_links {n a z m : ℕ} {φ : H1} {hφ}
    (j : Fin a → PhysicalFiniteHeightLayer φ hφ) (cur : PhysicalFiniteHeightLayer φ hφ)
    (S : Fin n → WallOp) (t : Fin (n+1) → ℝ) (L D : ℝ → ℝ)
    (cut : Fin (z+1) → Fin (n+1)) (next : Fin m → WallOp) (idn : Fin z → Fin m)
    (V α d rough h : ℝ) :
    let B := jointWallPhysicalAncestor j
    let all := Fin.snoc (α:=fun _ => PhysicalFiniteHeightLayer φ hφ) j cur
    let A := fun i => ancestorPhysical (jointWallPhysicalAncestor all (t i)) (L (t i)) (D (t i))
    let e := cut (Fin.last z)
    cut 0=0 → Monotone cut → cur.θ=V^(-(2/3+α)) → cur.age≤V^d → (cur.L:ℝ)≤V →
    t (Fin.last n)-t e≤h →
    (∀ i : Fin z,let p := cut i.castSucc;let q := cut i.succ
      t q-t p=h ∧ next (idn i)=jointWallConjugatedFlow (A p) (A q) (jointWallSlice S p q)) →
    ‖jointWallConjugatedFlow (A e) (A (Fin.last n)) (jointWallSlice S e (Fin.last n))‖≤Real.exp (rough*(t (Fin.last n)-t e)) →
    JointWallChildLinks (φ:=φ) (hφ:=hφ) S t B L D V α d rough h next := by
  intro B all A e start ord θ age cap rem full tail
  have split (p : Fin (n+1)) := joint_wall_appended_ancestor j cur (t p) (L (t p)) (D (t p))
  refine ⟨cur,z,cut,start,ord,θ,age,cap,rem,?_,?_⟩
  · intro i
    refine ⟨(full i).1,idn i,?_⟩
    have H := (full i).2.symm
    rw [show A (cut i.castSucc)=_ from split _,show A (cut i.succ)=_ from split _] at H
    exact H
  · rw [show A e=_ from split _,show A (Fin.last n)=_ from split _] at tail
    exact tail
end KS.Stability