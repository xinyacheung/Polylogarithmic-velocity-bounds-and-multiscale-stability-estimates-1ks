import KS.Stability.JointWalls.AffineRefinementOfWalls
import KS.Stability.JointWalls.PhysicalChildSlices
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Rebasing the start-time index leaves all four physical chart coefficients
and the actual endpoint operator intact. -/
theorem joint_wall_rebase_cell {φ : H1} {hφ} {s s' M : ℝ} {T : ℝ≥0}
    (U : CanonicalWallCell φ hφ s T M) (eq : s=s') :
    ∃ V : CanonicalWallCell φ hφ s' T M,V.l=U.l ∧ V.d=U.d ∧ V.v=U.v ∧ V.e=U.e ∧ V.S=U.S := by
  subst s'
  exact ⟨U,rfl,rfl,rfl,rfl,rfl⟩
/-- A coarse affine cell on the absolute physical clock is the slice of
any actual finer grid between the same two marked nodes. -/
theorem joint_wall_absolute_subwindow {φ : H1} {hφ} {m : ℕ} {M M' : ℝ}
    (t : Fin (m+1) → ℝ) (span : Fin m → ℝ≥0)
    (U : (i : Fin m) → CanonicalWallCell φ hφ (t i.castSucc) (span i) M')
    (p q : Fin (m+1)) (ord : Monotone t) (pq : p≤q) (sp : 0<t p)
    (clock : ∀ i,t i.castSucc+(span i).val=t i.succ)
    (H : ℝ≥0) (dur : H.val=t q-t p)
    (cell : CanonicalWallCell φ hφ (t p) H M)
    (wide : ∀ z,0<affineWall H cell.d cell.e z)
    (wall : ∀ i : Fin m,p ≤ i.castSucc → i.succ≤q → ∀ r∈Icc (0:ℝ) (span i).val,
      (U i).l+(U i).v*r=cell.l+cell.v*((t i.castSucc-t p)+r) ∧
      (U i).d+(U i).e*r=cell.d+cell.e*((t i.castSucc-t p)+r)) :
    cell.S=jointWallSlice (fun i=>(U i).S) p q := by
  classical
  have pqv : p.val≤q.val:=pq
  let k:=q.val-p.val
  let ix:=fun i : Fin k=>(⟨p.val+i.val,by dsimp only [k] at i;omega⟩ : Fin m)
  let node:=fun i : Fin (k+1)=>(⟨p.val+i.val,by dsimp only [k] at i;omega⟩ : Fin (m+1))
  have lo (i) : p≤node i:=by change p.val≤p.val+i.val;omega
  have hi (i) : node i≤q:=by change p.val+i.val≤q.val;dsimp only [k] at i;omega
  let j:=fun i : Fin (k+1)=>(⟨t (node i)-t p,sub_nonneg.mpr (ord (lo i)),by
    exact (sub_le_sub_right (ord (hi i)) (t p)).trans_eq dur.symm⟩ : TimeInterval H)
  have st : j 0=initialTime H:=by
    apply Subtype.ext
    have e : node 0=p:=Fin.ext (Nat.add_zero _)
    change t (node 0)-t p=0;rw [e,sub_self]
  have en : j (Fin.last k)=terminalTime H:=by
    apply Subtype.ext
    have e : node (Fin.last k)=q:=by apply Fin.ext;change p.val+(q.val-p.val)=q.val;omega
    change t (node (Fin.last k))-t p=H.val;rw [e,dur]
  have nx (i : Fin k) : node i.succ=(ix i).succ:=by
    apply Fin.ext;change p.val+(i.val+1)=p.val+i.val+1;omega
  have dt (i : Fin k) : (j i.castSucc).val+(span (ix i)).val=(j i.succ).val:=by
    change (t (ix i).castSucc-t p)+(span (ix i)).val=t (node i.succ)-t p
    rw [nx];linarith only [clock (ix i)]
  have C (i : Fin k) := joint_wall_rebase_cell (U (ix i))
    (show t (ix i).castSucc=t p+(j i.castSucc).val by change _=t p+(t (ix i).castSucc-t p);ring)
  choose V coeff using C
  have works:=joint_wall_affine_refinement_of_walls cell sp wide j (fun i=>span (ix i)) st en dt V (by
    intro i r rr
    obtain ⟨hl,hd,hv,he,_⟩:=coeff i
    rw [hl,hd,hv,he]
    exact wall (ix i) (lo i.castSucc) (nx i ▸ hi i.succ) r rr)
  have eqn : (fun i=>(V i).S)=(fun i=>(U (ix i)).S):=funext (fun i=>(coeff i).2.2.2.2)
  rw [eqn] at works
  exact works
end KS.Stability