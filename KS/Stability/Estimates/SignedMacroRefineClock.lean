import KS.Stability.JointWalls.CompleteReceiverClock
import KS.Stability.JointWalls.ReceiverGridAgreement
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Refine the caller's actual grid to contain consecutive macro times
of a specified duration. The weighted operator is unchanged. -/
theorem signed_macro_refine_clock {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {A : ℕ→ℝ} {a : ℕ} {d α : ℝ} (w : JointWallPhysicalReceiverWindow φ hφ A a d α)
    (G : JointWallPhysicalReceiverGrid w) {h : ℝ} (hp : 0<h) :
    ∃ (H : JointWallPhysicalReceiverGrid w) (q : ℕ) (cut : Fin (q+1)→Fin (H.n+1)),
      G.flow=H.flow ∧ cut 0=0 ∧ Monotone cut ∧
      (∀ i : Fin q,H.t (cut i.succ)-H.t (cut i.castSucc)=h) ∧ w.b-H.t (cut (Fin.last q))<h := by
  obtain ⟨q,z,u,old,next,ord,st,en,o0,om,os,n0,nm,ns,rem⟩:=joint_wall_complete_receiver_clock G h hp
  obtain ⟨M,lip⟩:=physicalKSHeightSlope_uniform_lipschitz φ hφ w.start w.ordered
  obtain ⟨n,t,T,cut,U,t0,t1,mon,c0,cm,cs,clock,chart⟩:=joint_wall_marked_movement_cells
    (fun _ : Fin 1=>w.L) (fun _ s=>w.L s+w.D s) (fun _=>M) u ord st en zero_lt_one w.start w.ordered
    (fun _=>w.cover) (fun _ s hs=>lt_add_of_pos_right _ (w.wide s hs)) (fun _ s hs x _=>by
      apply (le_abs_self _).trans
      simpa only [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz (x₀:=x) (lip s hs))
  let H : JointWallPhysicalReceiverGrid w :=
    {n:=n,t:=t,T:=T,der:=M,U:=U 0,first:=t0,last:=t1,ord:=mon,clock:=clock,
     charts:=fun i r hr=>by simpa only [add_sub_cancel_left] using (chart 0 i).2.2 r hr,
     small:=fun i=>⟨(chart 0 i).1,(chart 0 i).2.1⟩}
  have eqn:=joint_wall_receiver_grid_agreement G H (fun i=>cut (old i)) (by rw [o0,c0]) (cm.comp om)
    (fun i=>(cs _).trans (os i))
  refine ⟨H,q,fun i=>cut (next i),eqn,(congrArg cut n0).trans c0,cm.comp nm,?_,?_⟩
  · intro i; change t _-t _=h;rw [cs,cs];exact ns i
  · change w.b-t _<h;rw [cs];exact rem
end KS.Stability

