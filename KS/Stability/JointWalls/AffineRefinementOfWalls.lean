import KS.Stability.JointWalls.CanonicalSteps
import KS.Stability.Clamped.PhysicalRestart
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Affine moving walls retain the same true chronological propagation across
arbitrary refinements including the translated starting wall and its velocity. -/
theorem joint_wall_affine_positive_refined_path {H : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {a l d v e M : ℝ} (ha : 0<a) (hd : ∀ t,0<affineWall H d e t) {N : ℕ}
    (j : Fin (N+1) → TimeInterval H) (T : Fin N → ℝ≥0)
    (start : j 0=initialTime H) (last : j (Fin.last N)=terminalTime H)
    (clock : ∀ i,(j i.castSucc).val+(T i).val=(j i.succ).val)
    (N₀ : ℝ) (U : (i : Fin N) → CanonicalWallCell φ hφ (a+(j i.castSucc).val) (T i) N₀)
    (static : ∀ i,0<(T i).val → (U i).l=l+v*(j i.castSucc).val ∧ (U i).d=d+e*(j i.castSucc).val ∧ (U i).v=v ∧ (U i).e=e)
    (f : CellL2) (W : ClampedEvolution φ hφ a (affineWall H l v) (affineWall H d e) v e M f) :
    W.path (terminalTime H)=wallForwardNodes (fun i=>(U i).S) (Fin.last N) f := by
  let L := affineWall H l v
  let D := affineWall H d e
  have width (z : TimeInterval H) : 0<D z := hd z
  have step (i : Fin N) : W.path (j i.succ)=(U i).S (W.path (j i.castSucc)) := by
    by_cases zero : (T i).val=0
    · have same : j i.castSucc=j i.succ:=Subtype.ext (by simpa only [zero,add_zero] using clock i)
      have endeq : terminalTime (T i)=initialTime (T i):=Subtype.ext zero
      have X:=(U i).forward (W.path (j i.succ))
      rw [endeq] at X
      exact ((((U i).W (W.path (j i.succ))).initial).symm.trans X).trans
        (congrArg (fun y=>(U i).S y) (congrArg W.path same.symm))
    have positive:=lt_of_le_of_ne (T i).property (Ne.symm zero)
    let r := (j i.castSucc).val
    have hc : r+(T i).val≤H.val := (clock i).le.trans (j i.succ).property.2
    let inc := windowInclusion r (j i.castSucc).property.1 hc
    have z0 : inc (initialTime (T i))=j i.castSucc := Subtype.ext (add_zero _)
    have z1 : inc (terminalTime (T i))=j i.succ := Subtype.ext (clock i)
    obtain ⟨hl,hd',hv,he⟩ := static i positive
    have eqL : (affineWall (T i) (U i).l (U i).v)=L.comp inc := by ext z;change (U i).l+(U i).v*z.val=l+v*(r+z.val);rw [hl,hv];dsimp only [r];ring
    have eqD : (affineWall (T i) (U i).d (U i).e)=D.comp inc := by ext z;change (U i).d+(U i).e*z.val=d+e*(r+z.val);rw [hd',he];dsimp only [r];ring
    let V := (U i).W (W.path (j i.castSucc))
    have restart : V.path=fun t=>W.path (inc t) := by
      have R := physical_clamped_restart φ hφ a ha L D width v e M N₀ f W r (j i.castSucc).property.1 hc
      dsimp only at R
      have R' : ∀ V' : ClampedEvolution φ hφ (a+r) (L.comp inc) (D.comp inc) v e N₀ (W.path (inc (initialTime (T i)))),V'.path=fun t=>W.path (inc t) := R
      rw [z0] at R'
      have use (P Q : C(TimeInterval (T i),ℝ)) (v₁ e₁ : ℝ)
          (pEq : P=L.comp inc) (qEq : Q=D.comp inc) (v0 : v₁=v) (e0 : e₁=e)
          (X : ClampedEvolution φ hφ (a+r) P Q v₁ e₁ N₀ (W.path (j i.castSucc))) :
          X.path=fun t=>W.path (inc t) := by
        subst P
        subst Q
        subst v₁
        subst e₁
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
/-- Operator identity for native subwindow trees on an affine coarse cell. -/
theorem joint_wall_affine_positive_refinement {H : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {a M N₀ : ℝ} (coarse : CanonicalWallCell φ hφ a H M) (ha : 0<a)
    (wide : ∀ t,0<affineWall H coarse.d coarse.e t) {N : ℕ}
    (j : Fin (N+1) → TimeInterval H) (T : Fin N → ℝ≥0)
    (start : j 0=initialTime H) (last : j (Fin.last N)=terminalTime H)
    (clock : ∀ i,(j i.castSucc).val+(T i).val=(j i.succ).val)
    (U : (i : Fin N) → CanonicalWallCell φ hφ (a+(j i.castSucc).val) (T i) N₀)
    (walls : ∀ i,0<(T i).val → (U i).l=coarse.l+coarse.v*(j i.castSucc).val ∧ (U i).d=coarse.d+coarse.e*(j i.castSucc).val ∧
      (U i).v=coarse.v ∧ (U i).e=coarse.e) :
    coarse.S=wallForwardNodes (fun i=>(U i).S) (Fin.last N) := by
  apply ContinuousLinearMap.ext
  intro f
  exact (coarse.forward f).symm.trans (joint_wall_affine_positive_refined_path ha wide j T start last clock N₀ U walls f (coarse.W f))
/-- Pointwise agreement of the physical walls suffices. Velocities on
zero-duration leaves can differ, since the true propagator there is identity. -/
theorem joint_wall_affine_refinement_of_walls {H : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {a M N₀ : ℝ} (coarse : CanonicalWallCell φ hφ a H M) (ha : 0<a)
    (wide : ∀ t,0<affineWall H coarse.d coarse.e t) {N : ℕ}
    (j : Fin (N+1) → TimeInterval H) (T : Fin N → ℝ≥0)
    (start : j 0=initialTime H) (last : j (Fin.last N)=terminalTime H)
    (clock : ∀ i,(j i.castSucc).val+(T i).val=(j i.succ).val)
    (U : (i : Fin N) → CanonicalWallCell φ hφ (a+(j i.castSucc).val) (T i) N₀)
    (walls : ∀ i r,r∈Icc (0:ℝ) (T i).val →
      (U i).l+(U i).v*r=coarse.l+coarse.v*((j i.castSucc).val+r) ∧
      (U i).d+(U i).e*r=coarse.d+coarse.e*((j i.castSucc).val+r)) :
    coarse.S=wallForwardNodes (fun i=>(U i).S) (Fin.last N) := by
  apply joint_wall_affine_positive_refinement coarse ha wide j T start last clock U
  intro i tp
  have zero:=walls i 0 ⟨le_rfl,tp.le⟩
  simp only [mul_zero,add_zero] at zero
  have one:=walls i (T i).val ⟨tp.le,le_rfl⟩
  have hv : (U i).v*(T i).val=coarse.v*(T i).val := by nlinarith only [one.1,zero.1]
  have he : (U i).e*(T i).val=coarse.e*(T i).val := by nlinarith only [one.2,zero.2]
  exact ⟨zero.1,zero.2,mul_right_cancel₀ tp.ne' hv,mul_right_cancel₀ tp.ne' he⟩
end KS.Stability