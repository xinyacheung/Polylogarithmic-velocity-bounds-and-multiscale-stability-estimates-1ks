import KS.Stability.Reverse.ClampedDriftFlux
import KS.Stability.PhysicalSpace.FlankFourthSpatialDerivative
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

/-- At fixed terminal age, dilation cancels the half-density contribution
in the real KS drift. The surviving velocity derivative is +U_x/2. -/
theorem reverse_actual_drift_flux (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {p dp z : CellL2} (H : C1ZeroExtension p dp z)
    (t l w v e : ℝ) (ht : 0<t) (hw : 0<w) (q dq : C(ℝ,ℝ)) (hq : ∀ x,HasDerivAt q (dq x) x) :
    let U := physicalKSHeightSlope φ hφ t
    let x := fun y : ℝ => l+w*y
    let b := fun y : ℝ => (v+e*y-U (x y))/w
    let P := jetRep z
    let D := jetDRep z
    (∫ y in (0:ℝ)..1,b y*P y*(q y*D y+dq y*P y)+(e/(2*w))*q y*(P y)^2)=
      roughCellPair (fun y => b y*dq y/2+deriv U (x y)/2*q y) p p := by
  intro U x b P D
  have C : ContDiff ℝ 1 U := (physicalKSHeightSlope_space_contDiff_four φ hφ ht).of_le (by norm_num)
  have xc : Continuous x := continuous_const.add (continuous_const.mul continuous_id)
  let bc : C(ℝ,ℝ) := ⟨b,((continuous_const.add (continuous_const.mul continuous_id)).sub (C.continuous.comp xc)).div_const w⟩
  let db : C(ℝ,ℝ) := ⟨fun y => (e-(deriv U (x y))*w)/w, (continuous_const.sub (
    ((contDiff_one_iff_deriv.mp C).2.comp xc).mul continuous_const)).div_const w⟩
  have b' (y : ℝ) : HasDerivAt bc (db y) y := by
    have X : HasDerivAt x w y := by
      simpa only [x,id_eq,mul_one] using ((hasDerivAt_id y).const_mul w).const_add l
    have vel := (((C.differentiable (by norm_num)) (x y)).hasDerivAt).comp y X
    have aff : HasDerivAt (fun y : ℝ => v+e*y) e y := by
      simpa only [id_eq,mul_one] using ((hasDerivAt_id y).const_mul e).const_add v
    exact (aff.sub vel).div_const w
  have A := reverse_clamped_drift_flux H q dq bc db (e/(2*w)) hq b'
  apply A.trans
  apply integral_congr_ae (μ := cellMeasure)
  apply Eventually.of_forall
  intro y
  change (b y*dq y/2+(e/(2*w)-(e-deriv U (x y)*w)/w/2)*q y)*(p y*p y)=_
  field_simp [hw.ne']
  ring
end KS.Stability
