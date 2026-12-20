import KS.Stability.JointWalls.ReturnedNormBudget
import KS.Stability.JointWalls.WeightedCellMass
import KS.Stability.Reverse.ActualCellWeight
import KS.Stability.Reverse.ActualCellSlopeJets
import KS.Stability.Clamped.ForwardCanonicalField
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Uniform return estimate in terms of actual canonical cell energy and
physical conjugated trajectory. No extension enters the final statement. -/
theorem actual_forward_raw_cell {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) {p dp z : CellL2}
    (jet : CellZeroTraceJet p dp z) (t l w : ℝ) (ht : 0<t) (hw : 0<w)
    (htI : ∀ i,t∈Icc (j i).a (j i).b)
    (buf : ∀ i x,x∈Icc l (l+w) → x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
      Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ))) :
    let b := fun x => -(∑ i,(j i).observe 0 0 x t)
    let S := fun x => -(deriv (fun ξ => ∑ i,(j i).observe 0 0 ξ t) x)
    let Y := fun x => Real.exp (b x)*((Real.sqrt w)⁻¹*jetRep z ((x-l)/w))
    let q := fun y => Real.exp (2*b (l+w*y))
    w⁻¹^2*roughCellPair q dp dp+w⁻¹^4*roughCellPair q z z ≤
      6*(∫ x,(deriv (deriv Y) x)^2)+9*(∫ x,(Y x)^2)+
        4*(513*(∫ x,(S x^2*Y x)^2)+34*(∫ x,(deriv S x*Y x)^2)) := by
  intro b S Y q
  obtain ⟨Bpos,Apos,bvpos,derpos,K,lippos⟩ := reverse_actual_cell_weight j t l w ht hw htI buf
  obtain ⟨b₀,_,_,bb,k,L⟩ := actual_finite_ancestor_common_extension j 0 0 t l (l+w) ht
    (lt_add_of_pos_right _ hw) htI buf
  let B := -Bpos
  let A := -Apos
  let S₀ := fun x => -deriv b₀ x
  have Kshift : LipschitzWith k S₀ := L.neg
  have der (y : ℝ) : HasDerivAt B (A y) y := (derpos y).neg
  have lip : LipschitzWith K A := lippos.neg
  have bv (y : ℝ) (hy : y∈Icc (0:ℝ) 1) : B y=b (l+w*y) := by
    change -Bpos y=-(∑ i,(j i).observe 0 0 (l+w*y) t)
    rw [bvpos y hy]
  have eq (y : ℝ) (hy : y∈Icc (0:ℝ) 1) : q y=Real.exp (2*B y) := by
    dsimp only [q];rw [bv y hy]
  have slotspos := reverse_actual_cell_slope_jets j t l w ht hw htI buf Bpos Apos derpos bvpos
  have slots : ∀ᵐ y ∂cellMeasure,A y=w*S (l+w*y) ∧ deriv (A:ℝ → ℝ) y=w^2*deriv S (l+w*y) := by
    filter_upwards [slotspos] with y H
    change -Apos y=w*(-deriv (fun ξ => ∑ i,(j i).observe 0 0 ξ t) (l+w*y)) ∧
      deriv (fun z => -Apos z) y=w^2*deriv (fun ξ => -deriv (fun ζ => ∑ i,(j i).observe 0 0 ζ t) ξ) (l+w*y)
    rw [deriv.fun_neg,deriv.fun_neg,H.1,H.2]
    simp [mul_neg]
  have raw := joint_wall_returned_norm_budget jet B A der lip l w hw S S₀ Kshift
    (fun x hx => congrArg Neg.neg (bb (mem_Icc_of_Ioo hx))) slots
  let E := ancestorExpC B
  let hD := (ancestor_exp_rough_qualification B A der lip).2.2
  let Z := cellMulC E z+(2:ℝ) • cellMulC (E*A) dp+weakDerivProduct (E*A) hD p
  let Y' := fun x : ℝ => (Real.sqrt w)⁻¹*jetRep Z ((x-l)/w)
  have H := zero_trace_jet_C1 (ancestor_exp_rough_jet jet B A der lip)
  have same : Y'=Y := actual_forward_canonical_weighted_field b (zero_trace_jet_C1 jet) B H l w hw bv
  change w⁻¹^2*‖ancestorExp B dp‖^2+w⁻¹^4*‖ancestorExp B z‖^2≤
    6*(∫ x,(deriv (deriv Y') x)^2)+9*(∫ x,(Y' x)^2)+4*(513*(∫ x,(S x^2*Y' x)^2)+34*(∫ x,(deriv S x*Y' x)^2)) at raw
  rwa [same,joint_wall_weighted_cell_mass B q eq dp,joint_wall_weighted_cell_mass B q eq z] at raw
end KS.Stability