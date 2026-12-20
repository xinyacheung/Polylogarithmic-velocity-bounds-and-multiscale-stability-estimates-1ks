import KS.Stability.Estimates.MixedWallEmbedding
import KS.Stability.Estimates.NestedChildPullback
import KS.Stability.Estimates.CutoffNearData
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- Lifting a cut physical restriction returns exactly the localized
mother datum, including when a wall is inherited. -/
theorem localized_mother_reconstruction (lc dc lm dm : ℝ) (hc : 0<dc) (hm : 0<dm)
    (hn : Ioc lc (lc+dc) ⊆ Ioc lm (lm+dm)) (q : C(ℝ,ℝ)) (hq : MixedWallSupport lc dc lm dm q)
    (p : CellL2) :
    let A := wallCoordinateTransfer lc dc lm dm
    A (cellMulC q (ContinuousLinearMap.adjoint A p))=cellMulC (wallPullbackCoeff lm dm lc dc q) p := by
  intro A
  apply cell_restrict_dense.induction_on (p := fun p => A (cellMulC q (ContinuousLinearMap.adjoint A p))=
    cellMulC (wallPullbackCoeff lm dm lc dc q) p) p (isClosed_eq (by fun_prop) (by fun_prop))
  intro g
  dsimp only [A]
  rw [wall_coordinate_adjoint_on_continuous lc dc lm dm hc hm hn,mulC_restrict,
    mixed_wall_coordinate_on_supported lc dc lm dm hc hm hn _ (hq.mul _),mulC_restrict]
  congr 1
  ext y
  let z := (lm+dm*y-lc)/dc
  have hz : (lc+dc*z-lm)/dm=y := by dsimp [z]; field_simp [hc.ne',hm.ne']; ring
  change (Real.sqrt dm*(Real.sqrt dc)⁻¹)*(q z*((dc*(Real.sqrt dc)⁻¹*(Real.sqrt dm)⁻¹)*g ((lc+dc*z-lm)/dm)))=q z*g y
  rw [hz,wall_cross_factor dc dm hc]
  field_simp [(Real.sqrt_pos.mpr hc).ne',(Real.sqrt_pos.mpr hm).ne']
theorem supported_mother_datum_lift (D : NestedWallFamily T) (t : TimeInterval T)
    (q : C(ℝ,ℝ)) (I J : Set ℝ)
    (hq : MixedWallSupport (D.childLeft t) (D.childWidth t) (D.motherLeft t) (D.motherWidth t) q)
    (hI : ∀ z,z ∉ I → q z=0)
    (hJ : ∀ y ∈ J,q ((D.motherLeft t+D.motherWidth t*y-D.childLeft t)/D.childWidth t)=1)
    (p : CellL2) (hp : ∀ᵐ y ∂cellMeasure,y ∉ J → p y=0) :
    ∃ f : CellL2,D.forward t f=p ∧ ‖f‖=‖p‖ ∧ ∀ᵐ z ∂cellMeasure,z ∉ I → f z=0 := by
  let f := cellMulC q (D.reverse t p)
  have he : D.forward t f=p := (localized_mother_reconstruction _ _ _ _ (D.child_pos t) (D.mother_pos t) (D.nested t) q hq p).trans
    (cutoff_on_near_data _ J hJ p hp)
  have hi := nested_coordinate_isometry _ _ _ _ (D.child_pos t) (D.mother_pos t) (D.nested t) f f
  change inner ℝ (D.forward t f) (D.forward t f)=inner ℝ f f at hi
  rw [he,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hi
  refine ⟨f,he,(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hi.symm,?_⟩
  filter_upwards [cell_mulC_ae q (D.reverse t p)] with z hz h
  change f z=_ at hz
  rw [hz,hI z h,zero_mul]
end KS.Stability