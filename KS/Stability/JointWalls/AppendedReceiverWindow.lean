import KS.Stability.JointWalls.PhysicalReceiverWindow
import KS.Stability.JointWalls.ChildDomainInheritance
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The selected shallow strip is a genuine next receiver. Every older
physical layer is inherited on its entire clipped closed domain. -/
theorem joint_wall_appended_receiver_window {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {V : ℕ → ℝ} {a f : ℕ} {d α : ℝ} (w : JointWallPhysicalReceiverWindow φ hφ V a d α)
    (L D : Fin f → ℝ → ℝ) (mom : Fin f) (base vm ℓ k : ℝ) (i : ℤ)
    (Q : StoppedGridPair φ hφ L D mom w.a w.b base vm ℓ k i)
    (child : HLProtectedReceiver φ hφ (V (a+1)) d α)
    (lm : L mom=w.L) (dm : D mom=w.D)
    (geom : WallCover (L Q.child) (fun s=>L Q.child s+D Q.child s) w.a w.b ∧
      Convex ℝ (jointWallInteriorOn w.a w.b (L Q.child) (fun s=>L Q.child s+D Q.child s)))
    (wide : ∀ s∈Icc w.a w.b,0<D Q.child s)
    (time : Icc w.a w.b⊆Icc child.start child.finish)
    (center : child.center=(fun s=>base+(i:ℝ)*ℓ+ℓ/2+vm*w.b+Q.u*(s-w.b)))
    (width : child.width=Q.W) :
    ∃ c : JointWallPhysicalReceiverWindow φ hφ V (a+1) d α,
      c.a=w.a ∧ c.b=w.b ∧ c.L=L Q.child ∧ c.D=D Q.child ∧
      (∀ j,c.history j.castSucc=w.history j) ∧ c.history (Fin.last (a+1))=child ∧
      (fun j=>(c.history j).layer)=Fin.snoc (α:=fun _=>PhysicalFiniteHeightLayer φ hφ) (fun j=>(w.history j).layer) child.layer := by
  obtain ⟨p,old,last,snoc,ancTime,ancSpace⟩:=joint_wall_child_domain_ancestry V w.history child
    w.a w.b (L Q.child) (D Q.child) w.time time (by
      intro j s hs x hx
      have inside:=(joint_wall_pair_inheritance L D mom Q hs hx).1
      rw [lm,dm] at inside
      exact w.space j s hs x inside) (by
      intro s hs x hx
      rw [center,width]
      exact (joint_wall_pair_inheritance L D mom Q hs hx).2)
  exact ⟨⟨p,w.a,w.b,L Q.child,D Q.child,w.start,w.ordered,geom.1,geom.2,wide,ancTime,ancSpace⟩,
    rfl,rfl,rfl,rfl,old,last,snoc⟩
end KS.Stability