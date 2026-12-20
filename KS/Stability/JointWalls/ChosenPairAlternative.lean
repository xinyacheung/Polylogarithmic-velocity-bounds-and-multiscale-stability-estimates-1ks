import KS.Stability.JointWalls.ChildDomainInheritance
import KS.Stability.JointWalls.ActiveBranches
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- In a real selected near pair the deep branch pays the whole closed
clipped strip pointwise. The other branch gives the physical child on
precisely the same moving center and width. -/
theorem joint_wall_chosen_pair_alternative {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {V d α : ℝ} (p : HLProtectedReceiver φ hφ V d α) {f : ℕ}
    (L D : Fin f → ℝ → ℝ) (mom : Fin f) (a b base ℓ k κ : ℝ) (ix : ℤ)
    (Q : StoppedGridPair φ hφ L D mom a b base p.layer.speed ℓ k ix)
    (chosen : JointWallChosenChild p b (base+(ix:ℝ)*ℓ+ℓ/2+p.layer.speed*b) (b-a) Q.W κ Q.u) :
    (Q.u=p.layer.speed ∧ ∀ s∈Icc a b,∀ x∈Icc (L Q.child s) (L Q.child s+D Q.child s),
      p.layer.age*V^(2-κ)/2≤p.layer.bareObservation 0 0 s x) ∨
    ∃ c : HLProtectedReceiver φ hφ (V^(1-κ/2000)) d α,
      c.layer.speed=Q.u ∧ c.layer.epoch=b ∧ c.start=a ∧ c.finish=b ∧ c.width=Q.W ∧
      c.center=(fun s=>base+(ix:ℝ)*ℓ+ℓ/2+p.layer.speed*b+Q.u*(s-b)) := by
  have ab : b-(b-a)=a:=by ring
  rcases chosen with ⟨eqn,deep⟩|⟨c,speed,epoch,st,en,width,center⟩
  · refine Or.inl ⟨eqn,?_⟩
    rw [ab] at deep
    intro s hs x hx
    exact deep s hs x (joint_wall_pair_inheritance L D mom Q hs hx).2
  · exact Or.inr ⟨c,speed,epoch,st.trans ab,en,width,center⟩
end KS.Stability