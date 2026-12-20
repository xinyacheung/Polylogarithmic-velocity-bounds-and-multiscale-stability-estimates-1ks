import KS.Stability.JointWalls.TubeEndpoint
import KS.Stability.Estimates.CutoffNearData
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- Removing the shell cutoff at the two *outer* supported ends compares
the child and uncut mother forward states against the same physical receiver. -/
theorem joint_wall_comparison (lc dc lm dm : ℝ → ℝ) (ψ : C(ℝ,ℝ)) (o u w a b : ℝ)
    (f₀ fT mT g₀ test : CellL2) (I J : Set ℝ)
    (hi : ∀ z∈I,ψ ((lc a+dc a*z-(o+u*a))/w)=1)
    (hj : ∀ z∈J,ψ ((lc b+dc b*z-(o+u*b))/w)=1)
    (fSupp : ∀ᵐ z ∂cellMeasure,z∉I → f₀ z=0)
    (gSupp : ∀ᵐ z ∂cellMeasure,z∉J → test z=0)
    (dcpos : 0<dc b) (dmpos : 0<dm b)
    (nested : Ioc (lc b) (lc b+dc b)⊆Ioc (lm b) (lm b+dm b))
    (conserved : let A := fun t => wallCoordinateTransfer (lc t) (dc t) (lm t) (dm t)
      inner ℝ mT (A b test)=inner ℝ (A a f₀) g₀) :
    let A := fun t => wallCoordinateTransfer (lc t) (dc t) (lm t) (dm t)
    let pair := jointTubePair lc dc lm dm ψ o u w
    inner ℝ fT test-inner ℝ mT (A b test)=pair b fT (A b test)-pair a f₀ g₀ := by
  intro A pair
  let cut (t : ℝ) := ψ.comp (⟨fun z => (lc t+dc t*z-(o+u*t))/w,by fun_prop⟩ : C(ℝ,ℝ))
  have fa := cutoff_on_near_data (cut a) I hi f₀ fSupp
  have gb := cutoff_on_near_data (cut b) J hj test gSupp
  have iso := nested_coordinate_isometry (lc b) (dc b) (lm b) (dm b) dcpos dmpos nested
    (cellMulC (cut b) fT) test
  change inner ℝ (A b (cellMulC (cut b) fT)) (A b test)=inner ℝ (cellMulC (cut b) fT) test at iso
  rw [wall_multiplier_pair,gb] at iso
  change _=inner ℝ (A b (cellMulC (cut b) fT)) (A b test)-inner ℝ (A a (cellMulC (cut a) f₀)) g₀
  rw [iso,fa,conserved]
end KS.Stability