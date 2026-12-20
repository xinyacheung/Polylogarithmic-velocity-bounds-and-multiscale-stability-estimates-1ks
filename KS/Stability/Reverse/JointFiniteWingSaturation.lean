import KS.Stability.Reverse.JointWingGainSaturation
open Set MeasureTheory
namespace KS.Stability

/-- All wing conditions are imposed only through the radius of the actual
compact cutoff. Later phases see exactly the same step energy. -/
theorem reverse_joint_finite_wing_saturation (F χ : ℝ→ℝ) (cf : Continuous F)
    (cw : Continuous χ) {c W R g M P : ℝ} (cp : 0≤c) (cW : c≤W) (WR : W≤R)
    (gp : 0≤g) (mp : 0≤M) (pp : 0≤P) (nn : ∀ x,0≤χ x)
    (flat : ∀ x∈Icc (0:ℝ) W,χ x=1) (core : ∀ x∈Icc (0:ℝ) c,-M≤F x)
    (off : ∀ x,R<x → χ x=0 ∧ F x=0)
    (wing : ∀ y∈Icc c R,g*(∫ x in c..y,χ x)-P≤∫ x in c..y,F x) :
    ∀ y,0≤y → g*min y W-((M+g)*c+P)≤∫ x in (0:ℝ)..y,F x := by
  apply reverse_joint_wing_gain_saturation F χ cf cw cp cW gp mp pp nn flat core
  intro y cy
  rcases le_total y R with yr|ry
  · exact wing y ⟨cy,yr⟩
  have trim (v : ℝ→ℝ) (cv : Continuous v) (zero : ∀ x,R<x → v x=0) :
      (∫ x in c..y,v x)=∫ x in c..R,v x := by
    have H := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (cv.intervalIntegrable c R) (cv.intervalIntegrable R y)
    have E : (∫ x in R..y,v x)=0 := by
      rw [intervalIntegral.integral_of_le ry]
      exact setIntegral_eq_zero_of_forall_eq_zero (fun x hx => zero x hx.1)
    rwa [E,add_zero,eq_comm] at H
  rw [trim χ cw (fun x hx => (off x hx).1),trim F cf (fun x hx => (off x hx).2)]
  exact wing R ⟨cW.trans WR,le_rfl⟩
end KS.Stability
