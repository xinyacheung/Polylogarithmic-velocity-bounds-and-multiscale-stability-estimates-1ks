import KS.Stability.Localization.FourthMollification
import KS.Stability.Localization.HyperbolicJacobian
open Set MeasureTheory
namespace KS.Stability
/-- Uniform parameter law on [0,1] induces an average over the genuine
right translations [s,2s]. Only actual square mass there is used. -/
theorem local_far_mean (u : ℝ→ℝ) (cu : Continuous u) (x : ℝ) {s : ℝ} (sp : 0<s)
    (mass : (∫ y in x+s..x+2*s,(u y)^2)≤1) :
    let π : Measure ℝ := volume.restrict (Ioc 0 1)
    let v := fun θ => u (x+s+s*θ)
    |∫ θ,v θ ∂π|≤Real.sqrt s⁻¹ := by
  intro π v
  have cv : Continuous v := cu.comp (continuous_const.add (continuous_const.mul continuous_id))
  let m := ∫ θ in (0:ℝ)..1,v θ
  have h (θ : ℝ) : 0≤(v θ)^2-2*m*v θ+m^2 := by nlinarith only [sq_nonneg (v θ-m)]
  have nonneg := intervalIntegral.integral_nonneg (μ:=volume) (zero_le_one : (0:ℝ)≤1) (fun θ _ => h θ)
  have cq : Continuous (fun θ => (v θ)^2-2*m*v θ) := (cv.pow 2).sub (continuous_const.mul cv)
  have cm : Continuous (fun θ => 2*m*v θ) := continuous_const.mul cv
  have cv2 : Continuous (fun θ => (v θ)^2) := cv.pow 2
  rw [intervalIntegral.integral_add (cq.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_sub (cv2.intervalIntegrable _ _) (cm.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul] at nonneg
  have vari : m^2≤∫ θ in (0:ℝ)..1,(v θ)^2 := by change _≤_ - 2*m*m+_ at nonneg; nlinarith only [nonneg]
  have changeVar := intervalIntegral.integral_comp_add_mul (fun y => (u y)^2) (a:=0) (b:=1) sp.ne' (x+s)
  simp only [mul_zero,add_zero,mul_one,smul_eq_mul] at changeVar
  change (∫ θ in (0:ℝ)..1,(v θ)^2)=s⁻¹*(∫ y in x+s..x+s+s,(u y)^2) at changeVar
  rw [show x+s+s=x+2*s by ring] at changeVar
  have pay := vari.trans (changeVar.le.trans (mul_le_mul_of_nonneg_left mass (inv_nonneg.mpr sp.le)))
  rw [mul_one] at pay
  have M : (∫ θ,v θ ∂π)=m := (intervalIntegral.integral_of_le zero_le_one).symm
  rw [M,←Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt pay
end KS.Stability