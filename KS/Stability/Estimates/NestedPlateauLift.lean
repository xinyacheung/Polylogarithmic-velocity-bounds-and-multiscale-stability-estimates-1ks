import KS.Stability.Estimates.SupportedMotherDatumLift
import KS.Stability.Estimates.InheritedWallBranches
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- The mask required to lift rough mother data only needs continuity.
Its plateau and its support can therefore be placed at any two radii. -/
noncomputable def liftMask (o a b : ℝ) : C(ℝ,ℝ) :=
  ⟨fun z => max 0 (min 1 ((b- |z-o|)/(b-a))),by fun_prop⟩
theorem lift_mask_plateau (o a b z : ℝ) (hab : a<b) (hz : |z-o|≤a) : liftMask o a b z=1 := by
  change max 0 (min 1 ((b- |z-o|)/(b-a)))=1
  rw [min_eq_left ((le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith)),max_eq_right zero_le_one]
theorem lift_mask_exterior (o a b z : ℝ) (hab : a<b) (hz : b≤ |z-o|) : liftMask o a b z=0 := by
  change max 0 (min 1 ((b- |z-o|)/(b-a)))=0
  exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) (sub_nonneg.mpr hab.le)))
theorem nested_plateau_lift (D : NestedWallFamily T) (t : TimeInterval T) (o a b : ℝ)
    (hab : a<b) (J : Set ℝ)
    (hL : D.childLeft t=D.motherLeft t ∨ b≤o)
    (hR : D.childLeft t+D.childWidth t=D.motherLeft t+D.motherWidth t ∨ o+b≤1)
    (hJ : ∀ y ∈ J, |(D.motherLeft t+D.motherWidth t*y-D.childLeft t)/D.childWidth t-o|≤a)
    (p : CellL2) (hp : ∀ᵐ y ∂cellMeasure,y ∉ J → p y=0) :
    ∃ f : CellL2,D.forward t f=p ∧ ‖f‖=‖p‖ ∧
      ∀ᵐ z ∂cellMeasure,z ∉ Ioo (o-b) (o+b) → f z=0 := by
  let q := liftMask o a b
  apply supported_mother_datum_lift D t q _ J _ _ _ p hp
  · apply mixed_support_of_sides (D.child_pos t) q
    · exact hL.imp_right (fun h z hz => lift_mask_exterior o a b z hab
        ((by linarith only [h,hz] : b≤ -(z-o)).trans (neg_le_abs _)))
    · exact hR.imp_right (fun h z hz => lift_mask_exterior o a b z hab
        ((by linarith only [h,hz] : b≤z-o).trans (le_abs_self _)))
  · intro z hz
    apply lift_mask_exterior _ _ _ _ hab
    apply le_of_not_gt
    intro ht
    obtain ⟨hl,hu⟩ := abs_lt.mp ht
    exact hz ⟨by linarith only [hl],by linarith only [hu]⟩
  · exact fun y hy => lift_mask_plateau o a b _ hab (hJ y hy)
end KS.Stability