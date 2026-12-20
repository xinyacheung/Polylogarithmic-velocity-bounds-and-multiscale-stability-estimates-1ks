import KS.Stability.Estimates.SameWindowPhysicalCancellation
import KS.Stability.JointWalls.WallTransferPairing

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

/-- Coefficients have ordinary affine pullback; the half-density belongs to
the pulled state and must NOT be multiplied into the coefficient again. -/
noncomputable def wallPullbackCoeff (lc dc lm dm : ℝ) (a : C(ℝ,ℝ)) : C(ℝ,ℝ) :=
  ⟨fun y => a ((lc+dc*y-lm)/dm),a.continuous.comp
    (((continuous_const.add (continuous_const.mul continuous_id)).sub continuous_const).div_const dm)⟩

theorem mulC_restrict (a g : C(ℝ,ℝ)) :
    cellMulC a (cellRestrict g)=cellRestrict (a*g) := by
  apply Lp.ext
  filter_upwards [cell_mulC_ae a (cellRestrict g),cell_restrict_ae g,
    cell_restrict_ae (a*g)] with x h1 h2 h3
  simp only [h1,h2,h3,ContinuousMap.mul_apply]

/-- Exact common-child L² pairing, for two arbitrary rough L² elements. -/
theorem nested_pullback_inner (lc dc lm dm : ℝ) (f Q : CellL2) :
    inner ℝ (wallCoordinateTransfer lc dc lm dm f) Q =
      inner ℝ f (ContinuousLinearMap.adjoint (wallCoordinateTransfer lc dc lm dm) Q) :=
  (ContinuousLinearMap.adjoint_inner_right (wallCoordinateTransfer lc dc lm dm) f Q).symm

theorem nested_pullback_multiplier (lc dc lm dm : ℝ) (hc : 0<dc) (hm : 0<dm)
    (hsub : Ioc lc (lc+dc) ⊆ Ioc lm (lm+dm)) (a : C(ℝ,ℝ)) (Q : CellL2) :
    let R := ContinuousLinearMap.adjoint (wallCoordinateTransfer lc dc lm dm)
    R (cellMulC a Q)=cellMulC (wallPullbackCoeff lc dc lm dm a) (R Q) := by
  intro R
  apply cell_restrict_dense.induction_on
    (p := fun Q => R (cellMulC a Q)=cellMulC (wallPullbackCoeff lc dc lm dm a) (R Q)) Q
    (isClosed_eq (by fun_prop) (by fun_prop))
  intro g
  change ContinuousLinearMap.adjoint (wallCoordinateTransfer lc dc lm dm)
      (cellMulC a (cellRestrict g)) = _
  rw [mulC_restrict,wall_coordinate_adjoint_on_continuous lc dc lm dm hc hm hsub]
  change _ = cellMulC (wallPullbackCoeff lc dc lm dm a)
    (ContinuousLinearMap.adjoint (wallCoordinateTransfer lc dc lm dm) (cellRestrict g))
  rw [wall_coordinate_adjoint_on_continuous lc dc lm dm hc hm hsub,mulC_restrict]
  congr 1
  ext x
  change (dc*(Real.sqrt dc)⁻¹*(Real.sqrt dm)⁻¹)*(a ((lc+dc*x-lm)/dm)*g ((lc+dc*x-lm)/dm)) =
    a ((lc+dc*x-lm)/dm)*((dc*(Real.sqrt dc)⁻¹*(Real.sqrt dm)⁻¹)*g ((lc+dc*x-lm)/dm))
  ring

/-- The explicit square-root normalization on a dense class determines the
same bounded rough pullback R; no new pullback operator is substituted. -/
theorem nested_pullback_half_density (lc dc lm dm : ℝ) (hc : 0<dc) (hm : 0<dm)
    (hsub : Ioc lc (lc+dc) ⊆ Ioc lm (lm+dm)) (g : C(ℝ,ℝ)) :
    ContinuousLinearMap.adjoint (wallCoordinateTransfer lc dc lm dm) (cellRestrict g) =
      cellRestrict ((Real.sqrt dc/Real.sqrt dm) • wallPullbackCoeff lc dc lm dm g) := by
  rw [wall_coordinate_adjoint_on_continuous lc dc lm dm hc hm hsub]
  congr 1
  ext x
  change (dc*(Real.sqrt dc)⁻¹*(Real.sqrt dm)⁻¹)*g ((lc+dc*x-lm)/dm) =
    (Real.sqrt dc/Real.sqrt dm)*g ((lc+dc*x-lm)/dm)
  rw [wall_cross_factor dc dm hc]

theorem nested_cutoff_child_integral (lc dc lm dm : ℝ) (χ : C(ℝ,ℝ)) (f Q : CellL2) :
    inner ℝ (wallCoordinateTransfer lc dc lm dm (cellMulC χ f)) Q =
      ∫ y in (0:ℝ)..1,(χ y*f y)*
        (ContinuousLinearMap.adjoint (wallCoordinateTransfer lc dc lm dm) Q) y := by
  rw [nested_pullback_inner]
  exact cell_inner_from_reps (cell_mulC_ae χ f).symm EventuallyEq.rfl

/-- Both derivative scaling powers are kept when converting the mother
fourth/second-order form to the child physical derivative units. -/
theorem nested_fourth_pair_scale (lc dc lm dm : ℝ) (hc : dc≠0) (hm : dm≠0)
    (f Q : CellL2) :
    dm⁻¹^4*inner ℝ Q ((dm/dc)^2 • wallCoordinateTransfer lc dc lm dm f) =
      dc⁻¹^4*inner ℝ f ((dc/dm)^2 •
        ContinuousLinearMap.adjoint (wallCoordinateTransfer lc dc lm dm) Q) := by
  rw [inner_smul_right,real_inner_comm (wallCoordinateTransfer lc dc lm dm f) Q,
    nested_pullback_inner,inner_smul_right]
  field_simp [hc,hm]

theorem nested_second_pair_scale (lc dc lm dm : ℝ) (hc : dc≠0) (hm : dm≠0)
    (f Q : CellL2) :
    dm⁻¹^2*inner ℝ Q ((dm/dc) • wallCoordinateTransfer lc dc lm dm f) =
      dc⁻¹^2*inner ℝ f ((dc/dm) •
        ContinuousLinearMap.adjoint (wallCoordinateTransfer lc dc lm dm) Q) := by
  rw [inner_smul_right,real_inner_comm (wallCoordinateTransfer lc dc lm dm f) Q,
    nested_pullback_inner,inner_smul_right]
  field_simp [hc,hm]

end KS.Stability
