import KS.Stability.Clamped.ReverseAncestorAffineCollar
import KS.Stability.JointWalls.WeightedMotherSlots
import KS.Stability.PhysicalSpace.MotherLeafReserve
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
set_option maxHeartbeats 850000 in
noncomputable def jointWallPhysicalAncestor {n : ℕ} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (t : ℝ) : C(ℝ,ℝ) := by
  refine ⟨fun x => ∑ i,(j i).observe 0 0 x t,?_⟩
  apply continuous_finsetSum
  intro i _
  obtain ⟨K,b⟩ := observed_layer_space_lipschitz (j i) 0 0
  exact (b t).continuous

theorem joint_wall_physical_endpoint_mass (B : C(ℝ,ℝ)) (L R : ℝ → ℝ)
    (t o u κ : ℝ) (p : CellL2) :
    let l := L t
    let d := R t-L t
    let A := ancestorPhysical B l d
    let T := normalizedAffineTilt (κ*d) (-(κ*(l-(o+u*t))))
    roughCellPair (fun y => Real.exp (2*(A y+T y))) p p=
      ‖wallObservation L R o u κ t (ancestorExp A p)‖^2 := by
  intro l d A T
  have H := joint_wall_weighted_cell_mass (A+T) (fun y => Real.exp (2*(A y+T y))) (fun _ _ => rfl) p
  rw [←H,←joint_wall_ancestor_exp_add]
  apply congrArg (fun z : CellL2 => ‖z‖^2)
  change cellMulC ⟨fun y => Real.exp (normalizedAffineTilt (κ*d) (-(κ*(l-(o+u*t)))) y),_⟩ (ancestorExp A p)=_
  rw [normalized_affine_multiplier,neg_neg]
  unfold wallObservation
  rw [show κ*(l-(o+u*t))=κ*(L t-o-u*t) by dsimp only [l];ring]

end KS.Stability