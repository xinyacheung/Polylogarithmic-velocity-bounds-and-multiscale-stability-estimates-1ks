import KS.Stability.JointWalls.Receiver
import KS.Stability.Estimates.FixedNestedData
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- Receiving data supported on the actual physical window of radius h
pays exactly its two squared norms, independently of every interior cut. -/
theorem joint_wall_transfer_receiver (lc dc lm dm : ℝ → ℝ) (b o h u κ : ℝ) (hk : 0≤κ)
    (cd : 0<dc b) (md : 0<dm b) (nest : Ioc (lc b) (lc b+dc b)⊆Ioc (lm b) (lm b+dm b))
    (I : Set ℝ) (test : CellL2) (supp : ∀ᵐ z ∂cellMeasure,z∉I → test z=0)
    (near : ∀ z∈I,lc b+dc b*z∈Icc (o-h+u*b) (o+h+u*b)) :
    motherEndpointEnergy lm (fun t => lm t+dm t) (o+h) (o-h) u κ b
      (wallCoordinateTransfer (lc b) (dc b) (lm b) (dm b) test) ≤ 2*‖test‖^2 := by
  let c (x : ℝ) := ContinuousMap.const ℝ x
  let D := fixedNestedFamily (T := 0) (c (lm b)) (c (lc b)) (c (dm b)) (c (dc b))
    (fun _ _ => ⟨md,cd⟩) (fun _ _ => nest)
  let lo := (o-h+u*b-lm b)/dm b
  let hi := (o+h+u*b-lm b)/dm b
  have wt : lm b+dm b-lm b=dm b := by ring
  have eL : lm b+(lm b+dm b-lm b)*lo=o-h+u*b := by rw [wt]; dsimp [lo]; field_simp [md.ne']; ring
  have eR : lm b+(lm b+dm b-lm b)*hi=o+h+u*b := by rw [wt]; dsimp [hi]; field_simp [md.ne']; ring
  have H := joint_wall_receiver lm (fun t => lm t+dm t) b u κ hk D (initialTime _) lo hi I test supp (by
    intro z hz
    change lc b+dc b*z∈Icc (lm b+(lm b+dm b-lm b)*lo) (lm b+(lm b+dm b-lm b)*hi)
    rw [eL,eR]; exact near z hz) (by simpa only [wt] using md) wt rfl
  change motherEndpointEnergy lm _ (lm b-u*b+(lm b+dm b-lm b)*hi)
    (lm b-u*b+(lm b+dm b-lm b)*lo) u κ b _≤_ at H
  rw [show lm b-u*b+(lm b+dm b-lm b)*hi=o+h by linarith only [eR],
    show lm b-u*b+(lm b+dm b-lm b)*lo=o-h by linarith only [eL]] at H
  exact H
end KS.Stability