import KS.Stability.JointWalls.CanonicalSteps
import KS.Stability.Clamped.PhysicalRestart
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Restricting the global forward solution to the actual static root
cells yields precisely the canonical fine-grid product. -/
theorem joint_wall_root_static_grid {H : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {a l d M : ℝ} (ha : 0<a) (hd : 0<d) {N : ℕ}
    (j : Fin (N+1) → TimeInterval H) (T : Fin N → ℝ≥0)
    (start : j 0=initialTime H) (last : j (Fin.last N)=terminalTime H)
    (clock : ∀ i,(j i.castSucc).val+(T i).val=(j i.succ).val)
    (N₀ : ℝ) (U : (i : Fin N) → CanonicalWallCell φ hφ (a+(j i.castSucc).val) (T i) N₀)
    (static : ∀ i,(U i).l=l ∧ (U i).d=d ∧ (U i).v=0 ∧ (U i).e=0)
    (f : CellL2) (W : ClampedEvolution φ hφ a (affineWall H l 0) (affineWall H d 0) 0 0 M f) :
    W.path (terminalTime H)=wallForwardNodes (fun i=>(U i).S) (Fin.last N) f := by
  let L := affineWall H l 0
  let D := affineWall H d 0
  have width (z : TimeInterval H) : 0<D z := by simpa [D,affineWall] using hd
  have step (i : Fin N) : W.path (j i.succ)=(U i).S (W.path (j i.castSucc)) := by
    let r := (j i.castSucc).val
    have hc : r+(T i).val≤H.val := (clock i).le.trans (j i.succ).property.2
    let inc := windowInclusion r (j i.castSucc).property.1 hc
    have z0 : inc (initialTime (T i))=j i.castSucc := Subtype.ext (add_zero _)
    have z1 : inc (terminalTime (T i))=j i.succ := Subtype.ext (clock i)
    obtain ⟨hl,hd',hv,he⟩ := static i
    have eqL : (affineWall (T i) (U i).l (U i).v)=L.comp inc := by ext z;simp [L,affineWall,hl,hv]
    have eqD : (affineWall (T i) (U i).d (U i).e)=D.comp inc := by ext z;simp [D,affineWall,hd',he]
    let V := (U i).W (W.path (j i.castSucc))
    have restart : V.path=fun t=>W.path (inc t) := by
      have R := physical_clamped_restart φ hφ a ha L D width 0 0 M N₀ f W r (j i.castSucc).property.1 hc
      dsimp only at R
      have R' : ∀ V' : ClampedEvolution φ hφ (a+r) (L.comp inc) (D.comp inc) 0 0 N₀ (W.path (inc (initialTime (T i)))),V'.path=fun t=>W.path (inc t) := R
      rw [z0] at R'
      have use (P Q : C(TimeInterval (T i),ℝ)) (v e : ℝ)
          (pEq : P=L.comp inc) (qEq : Q=D.comp inc) (v0 : v=0) (e0 : e=0)
          (X : ClampedEvolution φ hφ (a+r) P Q v e N₀ (W.path (j i.castSucc))) :
          X.path=fun t=>W.path (inc t) := by
        subst P
        subst Q
        subst v
        subst e
        exact R' X
      exact use _ _ _ _ eqL eqD hv he V
    have act := (U i).forward (W.path (j i.castSucc))
    change V.path (terminalTime (T i))=_ at act
    rw [restart] at act
    change W.path (inc (terminalTime (T i)))=_ at act
    rwa [z1] at act
  have nodes (i : Fin (N+1)) : W.path (j i)=wallForwardNodes (fun i=>(U i).S) i f := by
    induction i using Fin.induction with
    | zero =>
      rw [start]
      change W.path (initialTime H)=f
      exact W.initial
    | succ i ih => rw [step,ih];rfl
  simpa only [last] using nodes (Fin.last N)
end KS.Stability