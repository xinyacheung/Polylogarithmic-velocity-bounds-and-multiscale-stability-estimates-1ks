import KS.Stability.JointWalls.PhysicalReceiverWindow
import KS.Stability.JointWalls.MarkedGridIdentity
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Refining the genuine current receiver to price its children preserves
its entire conjugated operator. Its two endpoint weights are physical
values of the same ancestor list at the same two times. -/
theorem joint_wall_receiver_grid_agreement {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {V : ℕ → ℝ} {a : ℕ} {d α : ℝ} {w : JointWallPhysicalReceiverWindow φ hφ V a d α}
    (G H : JointWallPhysicalReceiverGrid w) (cut : Fin (G.n+1) → Fin (H.n+1))
    (first : cut 0=0) (co : Monotone cut) (stamp : ∀ i,H.t (cut i)=G.t i) :
    G.flow=H.flow := by
  have within (c : Fin G.n) (r : TimeInterval (G.T c)) : G.t c.castSucc+r.val∈Icc w.a w.b:=
    ⟨G.first.symm.trans_le ((G.ord (Fin.zero_le _)).trans (le_add_of_nonneg_right r.property.1)),
     (add_le_add (le_refl _) r.property.2).trans ((G.clock c).trans_le ((G.ord (Fin.le_last _)).trans_eq G.last))⟩
  have wide (c : Fin G.n) (r : TimeInterval (G.T c)) : 0<affineWall (G.T c) (G.U c).d (G.U c).e r:=by
    change 0<(G.U c).d+(G.U c).e*r.val
    rw [←(G.charts c r.val r.property).2];exact w.wide _ (within c r)
  have op:=joint_wall_marked_grid_identity G.t G.T G.U H.t H.T H.U cut first co H.ord
    (G.first.symm ▸ w.start) stamp (H.last.trans G.last.symm) H.clock G.clock wide (by
      intro c i lo hi r rr
      let z:=H.t i.castSucc-G.t c.castSucc+r
      have lo' : G.t c.castSucc≤H.t i.castSucc:=(stamp _).symm.trans_le (H.ord lo)
      have hi' : H.t i.castSucc+(H.T i).val≤G.t c.succ:=(H.clock i).trans_le ((H.ord hi).trans_eq (stamp _))
      have zr : z∈Icc (0:ℝ) (G.T c).val:=by
        dsimp only [z];exact ⟨add_nonneg (sub_nonneg.mpr lo') rr.1,by linarith only [hi',rr.2,G.clock c]⟩
      have shift : G.t c.castSucc+z=H.t i.castSucc+r:=by dsimp only [z];ring
      obtain ⟨ll,dd⟩:=G.charts c z zr
      rw [shift] at ll dd
      exact ⟨(H.charts i r rr).1.symm.trans ll,(H.charts i r rr).2.symm.trans dd⟩)
  unfold JointWallPhysicalReceiverGrid.flow
  rw [op]
end KS.Stability