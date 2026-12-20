import KS.Stability.JointWalls.Generation
import KS.Stability.Estimates.NestedPlateauLift
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- A true clipped-cell lift, on one endpoint chart only. The physical
support is kept inside its own smaller radius even at inherited boundaries. -/
theorem joint_wall_physical_lift (lc dc lm dm center W r R : ℝ) (hd : 0<dc) (hm : 0<dm)
    (clipL : lc=max lm (center-3*W)) (clipR : lc+dc=min (lm+dm) (center+3*W))
    (hr : r<R) (margin : R≤3*W) (J : Set ℝ)
    (near : ∀ y∈J,|lm+dm*y-center|≤r)
    (p : CellL2) (supp : ∀ᵐ y ∂cellMeasure,y∉J → p y=0) :
    ∃ f : CellL2,wallCoordinateTransfer lc dc lm dm f=p ∧ ‖f‖=‖p‖ ∧
      ∀ᵐ z ∂cellMeasure,z∉{z : ℝ | |lc+dc*z-center|<R} → f z=0 := by
  let c (x : ℝ) := ContinuousMap.const ℝ x
  have nest : Ioc lc (lc+dc)⊆Ioc lm (lm+dm) := fun x hx =>
    ⟨lt_of_le_of_lt ((le_max_left ..).trans_eq clipL.symm) hx.1,hx.2.trans (clipR.trans_le (min_le_left ..))⟩
  let D := fixedNestedFamily (T := 0) (c lm) (c lc) (c dm) (c dc)
    (fun _ _ => ⟨hm,hd⟩) (fun _ _ => nest)
  let t : TimeInterval 0 := initialTime 0
  let o := (center-lc)/dc
  have lft : lc=lm ∨ R/dc≤o := by
    rcases le_total (center-3*W) lm with h|h
    · exact Or.inl (clipL.trans (max_eq_left h))
    · right; apply (div_le_div_iff_of_pos_right hd).mpr
      rw [clipL,max_eq_right h]; linarith only [margin]
  have rgt : lc+dc=lm+dm ∨ o+R/dc≤1 := by
    rcases le_total (lm+dm) (center+3*W) with h|h
    · exact Or.inl (clipR.trans (min_eq_left h))
    · right; dsimp only [o]
      rw [←add_div,div_le_one hd]
      have E := clipR.trans (min_eq_right h)
      linarith only [E,margin]
  obtain ⟨f,F,fn,hf⟩ := nested_plateau_lift D t o (r/dc) (R/dc) ((div_lt_div_iff_of_pos_right hd).mpr hr)
    J lft rgt (by
      intro y hy
      change |(lm+dm*y-lc)/dc-(center-lc)/dc|≤r/dc
      rw [←sub_div,abs_div,abs_of_pos hd]
      apply (div_le_div_iff_of_pos_right hd).mpr
      simpa only [show lm+dm*y-lc-(center-lc)=lm+dm*y-center by ring] using near y hy) p supp
  refine ⟨f,F,fn,?_⟩
  filter_upwards [hf] with z hz hn
  apply hz
  intro hi
  apply hn
  apply abs_lt.mpr
  dsimp only [o] at hi
  have l : (center-lc-R)/dc<z := by simpa only [sub_div] using hi.1 
  have rgt' : z<(center-lc+R)/dc := by simpa only [add_div] using hi.2
  have a := (div_lt_iff₀ hd).mp l
  have b := (lt_div_iff₀ hd).mp rgt'
  constructor <;> nlinarith only [a,b]
end KS.Stability
