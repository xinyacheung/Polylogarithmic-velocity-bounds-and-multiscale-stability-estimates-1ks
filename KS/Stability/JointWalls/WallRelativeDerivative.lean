import KS.Stability.Estimates.UnitaryWallTransport
import Mathlib.Analysis.SpecialFunctions.Sqrt
open Set MeasureTheory
namespace KS.Stability
private theorem sqrt_relative_rate (d : ℝ → ℝ) (t e : ℝ)
    (hd : HasDerivAt d e t) (h : 0<d t) :
    HasDerivAt (fun r => Real.sqrt (d r)) (Real.sqrt (d t)*(e/(2*d t))) t := by
  apply (hd.sqrt h.ne').congr_deriv
  field_simp [(Real.sqrt_pos.mpr h).ne',h.ne']
  nlinarith only [congrArg (fun z : ℝ => z*e) (Real.sq_sqrt h.le)]
/-- Time derivative at fixed mother coordinate of the unitary transfer of a
fixed zero-extended child profile. Both wall speeds enter the relative velocity. -/
theorem relative_wall_derivative (lm lc dm dc f : ℝ → ℝ) (t y vm vc em ec : ℝ)
    (hm : HasDerivAt lm vm t) (hc : HasDerivAt lc vc t) (hmd : HasDerivAt dm em t)
    (hcd : HasDerivAt dc ec t) (hmpos : 0<dm t) (hcpos : 0<dc t)
    (hf : DifferentiableAt ℝ f ((lm t+dm t*y-lc t)/dc t)) :
    let z := (lm t+dm t*y-lc t)/dc t
    let η := Real.sqrt (dm t)/Real.sqrt (dc t)
    HasDerivAt (fun r => (Real.sqrt (dm r)/Real.sqrt (dc r))*f ((lm r+dm r*y-lc r)/dc r))
      (η*((em/(2*dm t)-ec/(2*dc t))*f z+((vm+em*y-vc-ec*z)/dc t)*deriv f z)) t := by
  intro z η
  have sm := sqrt_relative_rate dm t em hmd hmpos
  have sc := sqrt_relative_rate dc t ec hcd hcpos
  have hη : HasDerivAt (fun r => Real.sqrt (dm r)/Real.sqrt (dc r))
      (η*(em/(2*dm t)-ec/(2*dc t))) t := by
    apply (sm.div sc (Real.sqrt_pos.mpr hcpos).ne').congr_deriv
    dsimp only [η]
    field_simp [(Real.sqrt_pos.mpr hcpos).ne',hmpos.ne',hcpos.ne']
  have hz : HasDerivAt (fun r => (lm r+dm r*y-lc r)/dc r)
      ((vm+em*y-vc-ec*z)/dc t) t := by
    apply (((hm.add (hmd.mul_const y)).sub hc).div hcd hcpos.ne').congr_deriv
    dsimp only [z,Pi.sub_apply,Pi.add_apply]
    field_simp [hcpos.ne']
  apply (hη.mul (hf.hasDerivAt.comp t hz)).congr_deriv
  dsimp only [Function.comp_apply,η,z]; ring
end KS.Stability