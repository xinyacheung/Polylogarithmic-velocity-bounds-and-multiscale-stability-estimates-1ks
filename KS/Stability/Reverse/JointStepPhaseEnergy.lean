import KS.Stability.Reverse.JointActualNormalizedPhase
open Set Filter MeasureTheory
namespace KS.Stability

/-- Exact change of the step objective for the actual half-jump a. This
is the full squared energy, hence the factor 4; the half-energy has factor 2.
The integral is oriented and covers both directions of phase motion. -/
theorem reverse_joint_step_phase_energy (U χ : ℝ→ℝ) (cU : Continuous U)
    (cw : Continuous χ) (ck : HasCompactSupport χ) (m a z Y : ℝ) :
    let S := fun q x => if x≤q then m+a else m-a
    let Q := fun q => ∫ x,χ x*(U x-S q x)^2
    Q Y-Q z=4*a*(∫ x in z..Y,χ x*(m-U x)) := by
  intro S Q
  let G := fun x => χ x*(m-U x)
  let F := fun x => χ x*(U x-(m-a))^2
  have cg : Continuous G := cw.mul (continuous_const.sub cU)
  have cf : Continuous F := cw.mul ((cU.sub continuous_const).pow 2)
  have kg : HasCompactSupport G := ck.mul_right (f':=fun x => m-U x)
  have kf : HasCompactSupport F := ck.mul_right (f':=fun x => (U x-(m-a))^2)
  have ig : Integrable G := cg.integrable_of_hasCompactSupport kg
  have if' : Integrable F := cf.integrable_of_hasCompactSupport kf
  have shift (q : ℝ) : Q q=(∫ x,F x)+4*a*(∫ x in Iic q,G x) := by
    have eq (x : ℝ) : χ x*(U x-S q x)^2=F x+4*a*((Iic q).indicator G x) := by
      by_cases hx : x≤q
      · rw [indicator_of_mem (show x∈Iic q from hx)]
        simp only [S,ite_eq_left hx,F,G]; ring
      · rw [indicator_of_notMem (show x∉Iic q from hx)]
        simp only [S,ite_eq_right hx,F,mul_zero,add_zero]
    dsimp only [Q]
    simp_rw [eq]
    rw [integral_add if' ((ig.indicator measurableSet_Iic).const_mul _),integral_const_mul,
      integral_indicator measurableSet_Iic]
  rw [shift,shift,←intervalIntegral.integral_Iic_sub_Iic (ig.integrableOn (s:=Iic z)) (ig.integrableOn (s:=Iic Y))]
  ring
end KS.Stability
