import KS.Stability.Reverse.JointActualWingGain
open Set MeasureTheory
namespace KS.Stability

/-- Turn the true signed wing integral into its saturated gain including
the central uncontrolled layer, for every phase displacement y≥0. -/
theorem reverse_joint_wing_gain_saturation (F χ : ℝ→ℝ) (cf : Continuous F)
    (cw : Continuous χ) {c W g M P : ℝ} (cp : 0≤c) (cW : c≤W)
    (gp : 0≤g) (mp : 0≤M) (pp : 0≤P) (nn : ∀ x,0≤χ x)
    (flat : ∀ x∈Icc (0:ℝ) W,χ x=1) (core : ∀ x∈Icc (0:ℝ) c,-M≤F x)
    (wing : ∀ y,c≤y → g*(∫ x in c..y,χ x)-P≤∫ x in c..y,F x) :
    ∀ y,0≤y → g*min y W-((M+g)*c+P)≤∫ x in (0:ℝ)..y,F x := by
  have early (d : ℝ) (dp : 0≤d) (dc : d≤c) : -M*d≤∫ x in (0:ℝ)..d,F x := by
    have H := intervalIntegral.integral_mono_on (μ:=volume) (f:=fun _ : ℝ => -M) dp
      intervalIntegrable_const (cf.intervalIntegrable _ _) (fun x hx => core x ⟨hx.1,hx.2.trans dc⟩)
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm d] using H
  intro y yp
  rcases le_total y c with yc|cy
  · rw [min_eq_left (yc.trans cW)]
    nlinarith only [early y yp yc,mul_le_mul_of_nonneg_right yc mp,mul_le_mul_of_nonneg_right yc gp,pp]
  let d := min y W
  have cd : c≤d := le_min cy cW
  have dy : d≤y := min_le_left _ _
  have flat' : (∫ x in c..d,χ x)=d-c := by
    calc
      _ = ∫ _ in c..d,(1:ℝ) := intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall (fun x hx =>
        flat x ⟨cp.trans (uIoc_of_le cd ▸ hx).1.le,(uIoc_of_le cd ▸ hx).2.trans (min_le_right _ _)⟩))
      _ = _ := by simp
  have pos := intervalIntegral.integral_nonneg (μ:=volume) dy (fun x _ => nn x)
  have both := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (cw.intervalIntegrable c d) (cw.intervalIntegrable d y)
  rw [flat'] at both
  have span : d-c≤∫ x in c..y,χ x := by linarith
  have past := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (cf.intervalIntegrable 0 c) (cf.intervalIntegrable c y)
  change g*d-((M+g)*c+P)≤_
  nlinarith only [past,early c cp le_rfl,wing y cy,mul_le_mul_of_nonneg_left span gp]
end KS.Stability
