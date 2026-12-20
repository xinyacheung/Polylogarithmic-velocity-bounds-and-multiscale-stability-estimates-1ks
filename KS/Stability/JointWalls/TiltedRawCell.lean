import KS.Stability.JointWalls.ReturnedNormBudget
import KS.Stability.JointWalls.TiltedCellWeight
import KS.Stability.JointWalls.TiltedSlopeJets
import KS.Stability.JointWalls.TiltedCanonicalField
import KS.Stability.JointWalls.WeightedCellMass
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Uniform return estimate in terms of actual canonical cell energy and
physical conjugated trajectory. No extension enters the final statement. -/
theorem joint_wall_tilted_raw_cell {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) {p dp z : CellL2}
    (jet : CellZeroTraceJet p dp z) (t l w o u β : ℝ) (ht : 0<t) (hw : 0<w)
    (htI : ∀ i,t∈Icc (j i).a (j i).b)
    (buf : ∀ i x,x∈Icc l (l+w) → x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
      Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ))) :
    let b := fun x => (∑ i,(j i).observe 0 0 x t)+β*(x-(o+u*t))
    let S := fun x => deriv (fun ξ => ∑ i,(j i).observe 0 0 ξ t) x+β
    let Y := fun x => Real.exp (b x)*((Real.sqrt w)⁻¹*jetRep z ((x-l)/w))
    let q := fun y => Real.exp (2*b (l+w*y))
    w⁻¹^2*roughCellPair q dp dp+w⁻¹^4*roughCellPair q z z ≤
      6*(∫ x,(deriv (deriv Y) x)^2)+9*(∫ x,(Y x)^2)+
        4*(513*(∫ x,(S x^2*Y x)^2)+34*(∫ x,(deriv S x*Y x)^2)) := by
  intro b S Y q
  obtain ⟨B,A,bv,der,K,lip⟩ := joint_wall_tilted_cell_weight j t l w o u β ht hw htI buf
  obtain ⟨b₀,_,_,bb,k,L⟩ := actual_finite_ancestor_common_extension j 0 0 t l (l+w) ht
    (lt_add_of_pos_right _ hw) htI buf
  let S₀ := fun x => deriv b₀ x+β
  have Kshift : LipschitzWith k S₀ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [S₀,Real.dist_eq,add_sub_add_right_eq_sub] using L.dist_le_mul x y
  have eq (y : ℝ) (hy : y∈Icc (0:ℝ) 1) : q y=Real.exp (2*B y) := by
    dsimp only [q,b]; rw [bv y hy]
  have slots := joint_wall_tilted_cell_slope_jets j t l w o u β ht hw htI buf B A der bv
  have raw := joint_wall_returned_norm_budget jet B A der lip l w hw S S₀ Kshift
    (fun x hx => congrArg (fun z => z+β) (bb (mem_Icc_of_Ioo hx))) slots
  let E := ancestorExpC B
  let hD := (ancestor_exp_rough_qualification B A der lip).2.2
  let Z := cellMulC E z+(2:ℝ) • cellMulC (E*A) dp+weakDerivProduct (E*A) hD p
  let Y' := fun x : ℝ => (Real.sqrt w)⁻¹*jetRep Z ((x-l)/w)
  have H := zero_trace_jet_C1 (ancestor_exp_rough_jet jet B A der lip)
  have same : Y'=Y := joint_wall_tilted_canonical_field j (zero_trace_jet_C1 jet) B H t l w o u β hw bv
  change w⁻¹^2*‖ancestorExp B dp‖^2+w⁻¹^4*‖ancestorExp B z‖^2≤
    6*(∫ x,(deriv (deriv Y') x)^2)+9*(∫ x,(Y' x)^2)+4*(513*(∫ x,(S x^2*Y' x)^2)+34*(∫ x,(deriv S x*Y' x)^2)) at raw
  rwa [same,joint_wall_weighted_cell_mass B q eq dp,joint_wall_weighted_cell_mass B q eq z] at raw
end KS.Stability