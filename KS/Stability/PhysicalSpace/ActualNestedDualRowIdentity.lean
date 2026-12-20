import KS.Stability.PhysicalSpace.ActualNestedDualProfiles
import KS.Stability.Estimates.NestedMixedChronologicalShell

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
set_option maxHeartbeats 800000

theorem actual_nested_energy_row_apply
    {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {s : ℝ}
    (D : NestedWallFamily T) {vc ec MU vm em MQ : ℝ} {f g : CellL2}
    (W : ClampedEvolution φ hφ s D.childLeft D.childWidth vc ec MU f)
    (V : ReverseClampedEvolution φ hφ s D.motherLeft D.motherWidth vm em MQ g)
    (bc : C(TimeInterval T,CellCoeffs)) (χ χ1 χ2 : C(ℝ,ℝ)) (r : ℝ) :
    let θ := projIcc 0 T.val T.property r
    (actualNestedDualProfiles D W V bc).energyRow r (spatialTestRestrict χ χ1 χ2)=
      inner ℝ (D.forward θ (cellMulC χ (W.path θ))) (V.physicalPath θ) := by
  intro θ
  change inner ℝ ((D.forward θ).adjoint (V.physicalPath θ))
    (cellMulC χ (W.path θ))=_
  rw [real_inner_comm]
  exact ContinuousLinearMap.adjoint_inner_right (D.forward θ)
    (cellMulC χ (W.path θ)) (V.physicalPath θ)

theorem actual_nested_shell_row_apply
    {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {s : ℝ}
    (lm lc dm dc : C(ℝ,ℝ)) (vm vc em ec MU MQ : ℝ) (f g : CellL2)
    (W : ClampedEvolution φ hφ s (wallTimeCoeffs lc) (wallTimeCoeffs dc) vc ec MU f)
    (V : ReverseClampedEvolution φ hφ s (wallTimeCoeffs lm) (wallTimeCoeffs dm) vm em MQ g)
    (hs : 0<s)
    (hpos : ∀ t ∈ Icc 0 T.val,0<dm t ∧ 0<dc t)
    (hsub : ∀ t ∈ Icc 0 T.val,Ioc (lc t) (lc t+dc t) ⊆ Ioc (lm t) (lm t+dm t))
    (bc : C(TimeInterval T,CellCoeffs))
    (hbc : ∀ t (y : Icc (0:ℝ) 1), bc t y= -(vc+ec*y.val-physicalKSHeightSlope φ hφ (s+t.val)
      (lc t.val+dc t.val*y.val))/dc t.val)
    (χ χ1 χ2 : C(ℝ,ℝ)) (r : ℝ) (hr : r∈Icc 0 T.val) :
    let D := fixedNestedFamily lm lc dm dc hpos hsub
    (actualNestedDualProfiles D W V bc).shellRow D r (spatialTestRestrict χ χ1 χ2)=
      actualNestedShellDensity lm lc dm dc vm vc em ec MU MQ f g W V χ1 χ2 r := by
  intro D
  let θ := projIcc 0 T.val T.property r
  have ht : θ.val=r := by simp only [θ,projIcc_of_mem T.property hr]
  let P := actualNestedDualProfiles D W V bc
  let U : C(ℝ,ℝ) := ⟨physicalKSHeightSlope φ hφ (s+θ.val),
    (physicalKSHeightSlope_space_contDiff_four φ hφ (add_pos_of_pos_of_nonneg hs θ.property.1)).continuous⟩
  let cb := physicalWallDrift U (lc r) (dc r) vc ec
  have hb : bc θ=⟨fun y => (-cb) y.val,(-cb).continuous.comp continuous_subtype_val⟩ := by
    ext y
    have H := hbc θ y
    rw [ht] at H
    change bc θ y= -((vc+ec*y.val-U (lc r+dc r*y.val))/dc r)
    rw [H]
    simp only [U,ContinuousMap.coe_mk,ht]
    ring
  have hbp : P.bp r=cellMulC (-cb) (P.p r) := by
    change cellMultiplication (bc θ) (P.p r)=_
    rw [hb]
    rfl
  have H := nested_shell_row_apply (nestedInverseWidthPower D 2)
    (nestedInverseWidthPower D 4) P.p P.p1 P.p2 P.q P.q1 P.q2 P.bp r
    (spatialTestRestrict χ χ1 χ2)
  change P.shellRow D r (spatialTestRestrict χ χ1 χ2)=_ at H
  have hm : inner ℝ (P.q r) (cellMulC χ1 (P.bp r))=
      ∫ z in (0:ℝ)..1,((U (lc r+dc r*z)-vc-ec*z)/dc r)*χ1 z*(P.p r) z*(P.q r) z := by
    rw [hbp,mulC_commute χ1 (-cb),mulC_neg,inner_neg_right,real_inner_comm]
    exact nested_material_shell_integral U (lc r) (dc r) vc ec χ1 (P.p r) (P.q r)
  change _= -(D.childWidth θ)⁻¹^4*inner ℝ (P.p2 r)
      ((2:ℝ) • cellMulC χ1 (P.q1 r)+cellMulC χ2 (P.q r))+
    (D.childWidth θ)⁻¹^4*inner ℝ ((2:ℝ) • cellMulC χ1 (P.p1 r)+cellMulC χ2 (P.p r)) (P.q2 r)+
    (D.childWidth θ)⁻¹^2*(inner ℝ (P.p1 r) (cellMulC χ1 (P.q r))-
      inner ℝ (cellMulC χ1 (P.p r)) (P.q1 r))+
    inner ℝ (P.q r) (cellMulC χ1 (P.bp r)) at H
  rw [hm] at H
  simpa only [P,actualNestedDualProfiles,NestedDualProfiles.shellRow,
    actualNestedShellDensity,D,fixedNestedFamily,NestedWallFamily.reverse,
    NestedWallFamily.forward,NestedWallFamily.reverseRatio,wallTimeCoeffs,
    ContinuousMap.coe_mk,θ,projIcc_of_mem T.property hr,U,div_eq_mul_inv] using H

end KS.Stability
