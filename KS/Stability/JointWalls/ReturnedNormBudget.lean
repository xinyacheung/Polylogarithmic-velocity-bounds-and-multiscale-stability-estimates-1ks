import KS.Stability.JointWalls.ReturnedPhysicalJets
import KS.Stability.JointWalls.ReturnedPhysicalBounds
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Bound the actual unconjugated jet components after multiplying by the
weight, which is exactly the order used in the shell commutator. -/
theorem joint_wall_returned_norm_budget {p dp z : CellL2} (jet : CellZeroTraceJet p dp z)
    (B A : C(ℝ,ℝ)) (hB : ∀ y,HasDerivAt B (A y) y) {K : ℝ≥0} (hA : LipschitzWith K A)
    (l w : ℝ) (hw : 0<w) (S S₀ : ℝ → ℝ) {k₀ : ℝ≥0} (hS : LipschitzWith k₀ S₀)
    (same : EqOn S₀ S (Ioo l (l+w)))
    (slot : ∀ᵐ y ∂cellMeasure,A y=w*S (l+w*y) ∧ deriv (A:ℝ → ℝ) y=w^2*deriv S (l+w*y)) :
    let E := ancestorExpC B
    let hD := (ancestor_exp_rough_qualification B A hB hA).2.2
    let Z := cellMulC E z+(2:ℝ) • cellMulC (E*A) dp+weakDerivProduct (E*A) hD p
    let Y := fun x : ℝ => (Real.sqrt w)⁻¹*jetRep Z ((x-l)/w)
    w⁻¹^2*‖ancestorExp B dp‖^2+w⁻¹^4*‖ancestorExp B z‖^2 ≤
      6*(∫ x,(deriv (deriv Y) x)^2)+9*(∫ x,(Y x)^2)+
        4*(513*(∫ x,(S x^2*Y x)^2)+34*(∫ x,(deriv S x*Y x)^2)) := by
  intro E hD Z Y
  have H := zero_trace_jet_C1 (ancestor_exp_rough_jet jet B A hB hA)
  have P := joint_wall_returned_physical_bounds H l w hw S₀ S hS same
  obtain ⟨gr,cr⟩ := joint_wall_returned_physical_jets jet B A hB hA l w hw S slot
  dsimp only at gr cr P
  rw [←gr,←cr]
  obtain ⟨slope,curve⟩ := P
  change (∫ x,(deriv Y x-S x*Y x)^2)≤(∫ x,(deriv (deriv Y) x)^2)/8+9*(∫ x,(Y x)^2)+(∫ x,(S x^2*Y x)^2) at slope
  change (∫ x,(deriv (deriv Y) x-2*(S x*deriv Y x)+S x^2*Y x-deriv S x*Y x)^2)≤
    5*(∫ x,(deriv (deriv Y) x)^2)+3*(513*(∫ x,(S x^2*Y x)^2)+34*(∫ x,(deriv S x*Y x)^2)) at curve
  change (∫ x,(deriv Y x-S x*Y x)^2)+(∫ x,(deriv (deriv Y) x-2*(S x*deriv Y x)+S x^2*Y x-deriv S x*Y x)^2)≤_
  have d0 : 0≤∫ x,(deriv (deriv Y) x)^2 := integral_nonneg (fun _ => sq_nonneg _)
  have q0 : 0≤∫ x,(S x^2*Y x)^2 := integral_nonneg (fun _ => sq_nonneg _)
  have l0 : 0≤∫ x,(deriv S x*Y x)^2 := integral_nonneg (fun _ => sq_nonneg _)
  linarith only [slope,curve,d0,q0,l0]
end KS.Stability