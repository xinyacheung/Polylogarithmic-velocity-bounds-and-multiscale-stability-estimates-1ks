import KS.Stability.Estimates.EnergyCurvatureProjection
import KS.Stability.Clamped.CurvatureSlicesVolterraJets
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}
noncomputable def curvatureLower (d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t)
    (b c : C(TimeInterval T,CellCoeffs)) : GreenFamily T := by
  let k := fun t => -(d t)⁻¹^2
  have hk : Continuous k := ((d.continuous.inv₀ (fun t => (hd t).ne')).pow 2).neg
  let I := ContinuousLinearMap.id ℝ CellL2
  let J := cellVolterra
  exact ⟨fun t => k t • I + (cellMultiplication (b t)).comp J +
    (cellMultiplication (c t)).comp (J.comp J),
    ((hk.smul (continuous_const (y := I))).add ((cellMultiplication.continuous.comp b.continuous).clm_comp continuous_const)).add
    ((cellMultiplication.continuous.comp c.continuous).clm_comp continuous_const)⟩

theorem curvature_lower_action (d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t)
    (b c : C(TimeInterval T,CellCoeffs)) (t : TimeInterval T) (q : CellL2) :
    curvatureLower d hd b c t (cellResolventD2 q)=greenLower d hd b c t q := by
  change _ + cellMultiplication _ (cellVolterra (cellResolventD2 q))+
    cellMultiplication _ (cellVolterra (cellVolterra (cellResolventD2 q)))=_
  rw [volterra_sq_resolventD2,volterra_resolventD2]; rfl

noncomputable def curvatureGenerator (d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t)
    (b c : C(TimeInterval T,CellCoeffs)) : GreenFamily T := by
  let k := fun t => -(d t)⁻¹^4
  have hk : Continuous k := ((d.continuous.inv₀ (fun t => (hd t).ne')).pow 4).neg
  let I := ContinuousLinearMap.id ℝ CellL2
  let L := curvatureLower d hd b c
  exact ⟨fun t => k t • I + (ContinuousLinearMap.adjoint (L t)).comp curvatureReconstruct,
    (hk.smul (continuous_const (y := I))).add ((ContinuousLinearMap.adjoint.continuous.comp L.continuous).clm_comp continuous_const)⟩

theorem curvature_generator_pair (d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t)
    (b c : C(TimeInterval T,CellCoeffs)) (t : TimeInterval T) (z q : CellL2) :
    inner ℝ (curvatureGenerator d hd b c t z) (cellResolventD2 q)=
    (-(d t)⁻¹^4)*inner ℝ z (cellResolventD2 q)+inner ℝ (curvatureReconstruct z) (greenLower d hd b c t q) := by
  change inner ℝ ((-(d t)⁻¹^4) • z + (ContinuousLinearMap.adjoint (curvatureLower d hd b c t)) (curvatureReconstruct z)) _=_
  rw [inner_add_left,real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left,curvature_lower_action]
end KS.Stability