import KS.Stability.JointWalls.PhysicalReceiverWindow
import KS.Stability.JointWalls.ChildChronology
import KS.Stability.JointWalls.TwoMarkedClocks
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Prepare one clock for an actual mother. It marks the old canonical
cells of the root to be priced and all complete child-rate windows. Its
two monotone node maps survive any subsequent simultaneous wall refinement. -/
theorem joint_wall_complete_receiver_clock {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {V : ℕ → ℝ} {a : ℕ} {d α : ℝ} {w : JointWallPhysicalReceiverWindow φ hφ V a d α}
    (G : JointWallPhysicalReceiverGrid w) (h : ℝ) (hp : 0<h) :
    ∃ (q z : ℕ) (u : Fin (z+1) → ℝ) (old : Fin (G.n+1) → Fin (z+1)) (next : Fin (q+1) → Fin (z+1)),
      Monotone u ∧ u 0=w.a ∧ u (Fin.last z)=w.b ∧
      old 0=0 ∧ Monotone old ∧ (∀ i,u (old i)=G.t i) ∧ next 0=0 ∧ Monotone next ∧
      (∀ i : Fin q,u (next i.succ)-u (next i.castSucc)=h) ∧ w.b-u (next (Fin.last q))<h := by
  obtain ⟨q,s,mono,st,en,C,lens,rem⟩:=joint_wall_child_chronology w.a w.b h w.ordered hp
  obtain ⟨z,u,old,x,strict,oo,xo,o0,x0,o1,x1,oldTime,xt⟩:=joint_wall_two_marked_clocks G.t s G.ord mono
    (G.first.trans st.symm) (G.last.trans en.symm)
  let next:=fun i : Fin (q+1)=>x i.castSucc
  have us : u 0=w.a:=by rw [←o0,oldTime,G.first]
  have ue : u (Fin.last z)=w.b:=by rw [←o1,oldTime,G.last]
  refine ⟨q,z,u,old,next,strict.monotone,us,ue,o0,oo,oldTime,?_,?_,?_,?_⟩
  · simpa only [next,Fin.castSucc_zero] using x0
  · exact fun i j le=>xo (show i.castSucc≤j.castSucc from le)
  · intro i;dsimp only [next];rw [xt,xt];exact lens i
  · dsimp only [next];rw [xt];exact rem
end KS.Stability