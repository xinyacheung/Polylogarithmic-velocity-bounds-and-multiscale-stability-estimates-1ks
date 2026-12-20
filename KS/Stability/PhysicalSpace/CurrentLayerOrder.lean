import KS.Stability.Estimates.ProtectedStoppedMeasuredDeep
import KS.Stability.PhysicalSpace.ActualMovingFiniteRectangleEnergy
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators Topology
namespace KS.Stability
/-- The receiving energy places the new layer first. The stopped scale
uses its natural terminal index. Every additive observable is identical,
including both open-foot residuals and the curvature representative. -/
theorem current_layer_sum {α : Type*} {n : ℕ} (j : Fin n → α) (cur : α) (f : α → ℝ) :
    (∑ i,f (Fin.cons (α := fun _ => α) cur j i))=
      ∑ i,f (Fin.snoc (α := fun _ => α) j cur i) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc]
  simp [add_comm]
theorem current_layer_measured_order {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (cur : PhysicalFiniteHeightLayer φ hφ)
    (p s₀ : ℝ) :
    let front := Fin.cons (α := fun _ => PhysicalFiniteHeightLayer φ hφ) cur j
    let last := Fin.snoc (α := fun _ => PhysicalFiniteHeightLayer φ hφ) j cur
    (∀ t x,(∑ i,(front i).observe p s₀ x t)=∑ i,(last i).observe p s₀ x t) ∧
    physicalFiniteJointSlopeRep front p s₀=physicalFiniteJointSlopeRep last p s₀ ∧
    physicalFiniteJointCurvatureRep front p s₀=physicalFiniteJointCurvatureRep last p s₀ ∧
    front 0=last (Fin.last n) := by
  intro front last
  refine ⟨fun t x => current_layer_sum j cur (fun k => k.observe p s₀ x t),?_,?_,?_⟩
  · funext z
    unfold physicalFiniteJointSlopeRep
    exact congrArg (· / 2) (current_layer_sum j cur (fun k => k.θ*deriv (k.bareObservation p s₀ z.1) z.2))
  · funext z
    exact current_layer_sum j cur (fun k => k.θ/2*(if 0<k.bareObservation p s₀ z.1 z.2 then
      deriv (physicalKSHeightSlope φ hφ z.1) (z.2+p*(z.1-s₀))+1/k.age else 0))
  · simp [front,last]
end KS.Stability