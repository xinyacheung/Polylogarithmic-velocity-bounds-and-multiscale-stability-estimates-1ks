import KS.Stability.Estimates.NestedActualWallShell
import KS.Stability.Clamped.ReverseWallCostData

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

/-- The continuous representative used in the actual strong time derivative
is exactly the coordinate-transfer expression used in the spatial identity. -/
theorem wall_jet_force_coordinate (lm lc dm dc : C(ℝ,ℝ))
    (r vm vc em ec : ℝ) (hc : 0<dc r) (hm : 0<dm r)
    (hsub : Ioc (lc r) (lc r+dc r) ⊆ Ioc (lm r) (lm r+dm r))
    {p dp z : CellL2} (H : CellZeroTraceJet p dp z) :
    coeffToCell (wallJetProfileD lm lc dm dc vm vc em ec z r) =
      wallCoordinateTransfer (lc r) (dc r) (lm r) (dm r)
        ((em/(2*dm r)-ec/(2*dc r)) • p+
          cellMulC (relativeWallVelocity (lc r) (dc r) (lm r) (dm r) vc ec vm em) dp) := by
  have HR := zero_trace_jet_C1 H
  have hp : p=cellRestrict (jetRep z) :=
    Lp.ext (HR.valueRep.trans (cell_restrict_ae _).symm)
  have hdp : dp=cellRestrict (jetDRep z) :=
    Lp.ext (HR.derivativeRep.trans (cell_restrict_ae _).symm)
  let β := em/(2*dm r)-ec/(2*dc r)
  let a : C(ℝ,ℝ) := β • jetRep z+
    relativeWallVelocity (lc r) (dc r) (lm r) (dm r) vc ec vm em*jetDRep z
  have ha : cellRestrict a=β • p+
      cellMulC (relativeWallVelocity (lc r) (dc r) (lm r) (dm r) vc ec vm em) dp := by
    dsimp only [a]
    rw [map_add,map_smul,← mulC_restrict,← hp,← hdp]
  have haz : ∀ x,x ∉ Ioo (0:ℝ) 1 → a x=0 := by
    intro x hx
    have ho : x≤0 ∨ 1≤x := by simpa only [mem_Ioo,not_and_or,not_lt] using hx
    simp only [a,ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply,
      (HR.outside x ho).1,(HR.outside x ho).2,smul_zero,mul_zero,add_zero]
  change _ = wallCoordinateTransfer (lc r) (dc r) (lm r) (dm r) (β • p+_)
  rw [← ha,wall_coordinate_on_supported (lc r) (dc r) (lm r) (dm r) hc hm hsub a haz]
  apply Lp.ext
  filter_upwards [coeff_to_cell_ae (wallJetProfileD lm lc dm dc vm vc em ec z r),
    cell_restrict_ae (wallForwardC (lc r) (dc r) (lm r) (dm r) a),
    ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with y hy hq hi
  rw [hy,hq]
  simp only [coeffClip,wallJetProfileD,ContinuousMap.coe_mk,clipToInterval,
    projIcc_of_mem zero_le_one ⟨hi.1.le,hi.2⟩]
  change (Real.sqrt (dm r)/Real.sqrt (dc r))*(β*jetRep z ((lm r+dm r*y-lc r)/dc r)+
    ((vm+em*y-vc-ec*((lm r+dm r*y-lc r)/dc r))/dc r)*jetDRep z ((lm r+dm r*y-lc r)/dc r)) =
    (Real.sqrt (dm r)*(Real.sqrt (dc r))⁻¹)*
      (β*jetRep z ((lm r+dm r*y-lc r)/dc r)+
        ((vm+em*((lc r+dc r*((lm r+dm r*y-lc r)/dc r)-lm r)/dm r)-vc-
          ec*((lm r+dm r*y-lc r)/dc r))/dc r)*jetDRep z ((lm r+dm r*y-lc r)/dc r))
  have he : (lc r+dc r*((lm r+dm r*y-lc r)/dc r)-lm r)/dm r=y := by
    field_simp [hc.ne',hm.ne']; ring
  rw [he,div_eq_mul_inv]

theorem fixed_cut_wall_force_coordinate (lm lc dm dc : C(ℝ,ℝ))
    (r vm vc em ec : ℝ) (hc : 0<dc r) (hm : 0<dm r)
    (hsub : Ioc (lc r) (lc r+dc r) ⊆ Ioc (lm r) (lm r+dm r))
    (χ χ1 χ2 : C(ℝ,ℝ))
    (hχ : ∀ x,HasDerivAt χ (χ1 x) x) (hχ1 : ∀ x,HasDerivAt χ1 (χ2 x) x)
    (U dU Z : ℝ → CellL2) (H : CellZeroTraceJet (U r) (dU r) (Z r)) :
    fixedCutWallForce lm lc dm dc vm vc em ec χ χ1 χ2 U dU Z r =
      wallCoordinateTransfer (lc r) (dc r) (lm r) (dm r)
        ((em/(2*dm r)-ec/(2*dc r)) • cellMulC χ (U r)+
          cellMulC (relativeWallVelocity (lc r) (dc r) (lm r) (dm r) vc ec vm em)
            (cellMulC χ (dU r)+cellMulC χ1 (U r))) :=
  wall_jet_force_coordinate lm lc dm dc r vm vc em ec hc hm hsub
    (zero_trace_jet_mul H χ χ1 χ2 hχ hχ1)

end KS.Stability
