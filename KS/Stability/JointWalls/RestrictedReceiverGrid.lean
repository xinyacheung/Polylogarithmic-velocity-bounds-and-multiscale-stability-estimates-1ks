import KS.Stability.JointWalls.PhysicalReceiverWindow
import KS.Stability.JointWalls.RestrictedChildGeometry
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Every actual contiguous subwindow carries exactly the selected part
of the original grid, and its weighted operator is literally the slice
with the same physical ancestor evaluated at its two absolute endpoints. -/
theorem joint_wall_restricted_receiver_grid {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {V : ℕ → ℝ} {a : ℕ} {d α : ℝ} (w : JointWallPhysicalReceiverWindow φ hφ V a d α)
    (G : JointWallPhysicalReceiverGrid w) (p q : Fin (G.n+1)) (pq : p≤q) :
    let B:=fun s=>ancestorPhysical (jointWallPhysicalAncestor (fun i=>(w.history i).layer) s) (w.L s) (w.D s)
    ∃ (c : JointWallPhysicalReceiverWindow φ hφ V a d α) (H : JointWallPhysicalReceiverGrid c),
      c.a=G.t p ∧ c.b=G.t q ∧ c.L=w.L ∧ c.D=w.D ∧ c.history=w.history ∧
      H.flow=jointWallConjugatedFlow (B (G.t p)) (B (G.t q)) (jointWallSlice (fun i=>(G.U i).S) p q) := by
  intro B
  have as₀ : w.a≤G.t p:=G.first.symm.trans_le (G.ord (Fin.zero_le p))
  have tb : G.t q≤w.b:=(G.ord (Fin.le_last q)).trans_eq G.last
  have st:=G.ord pq
  have sub:=Icc_subset_Icc as₀ tb
  obtain ⟨cover,hull,wide⟩:=joint_wall_restricted_child_geometry _ _ as₀ st tb w.cover w.hull w.wide
  let c : JointWallPhysicalReceiverWindow φ hφ V a d α:=
    {history:=w.history,a:=G.t p,b:=G.t q,L:=w.L,D:=w.D,start:=w.start.trans_le as₀,ordered:=st,
     cover:=cover,hull:=hull,wide:=wide,time:=fun i=>sub.trans (w.time i),
     space:=fun i s hs=>w.space i s (sub hs)}
  have le : p.val≤q.val:=pq
  let n:=q.val-p.val
  let ix:=fun i : Fin n=>(⟨p.val+i.val,by dsimp only [n] at i;omega⟩ : Fin G.n)
  let nd:=fun i : Fin (n+1)=>(⟨p.val+i.val,by dsimp only [n] at i;omega⟩ : Fin (G.n+1))
  have first : nd 0=p:=Fin.ext (Nat.add_zero _)
  have last : nd (Fin.last n)=q:=by apply Fin.ext;change p.val+(q.val-p.val)=q.val;omega
  have next (i : Fin n) : nd i.succ=(ix i).succ:=by apply Fin.ext;change p.val+(i.val+1)=p.val+i.val+1;omega
  let H : JointWallPhysicalReceiverGrid c:=
    {n:=n,t:=fun i=>G.t (nd i),T:=fun i=>G.T (ix i),der:=G.der,U:=fun i=>G.U (ix i),
     first:=congrArg G.t first,last:=congrArg G.t last,
     ord:=G.ord.comp (fun i j h=>by change p.val+i.val≤p.val+j.val;exact Nat.add_le_add_left h _),
     clock:=fun i=>(G.clock (ix i)).trans (congrArg G.t (next i).symm),
     charts:=fun i=>G.charts (ix i),small:=fun i=>G.small (ix i)}
  exact ⟨c,H,rfl,rfl,rfl,rfl,rfl,rfl⟩
end KS.Stability