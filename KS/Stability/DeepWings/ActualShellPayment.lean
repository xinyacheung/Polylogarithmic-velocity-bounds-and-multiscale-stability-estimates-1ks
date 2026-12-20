import KS.Stability.DeepWings.ActualMovingRelativeFlux
open Set MeasureTheory SchwartzMap
open scoped ContDiff
namespace KS.Stability

/-- The signed transport shell of the real relative energy is paid
by its own quadratic wing error and the actual template discrepancy
there. There is no velocity or phase assumption away from the support
of the moving shell derivative. -/
theorem actual_deep_wing_shell_payment (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) {t c d : ℝ} (tp : 0<t) (cd : c≤d)
    (χ S wing : ℝ → ℝ) (zₜ B C : ℝ) (_Bp : 0≤B) (_Cp : 0≤C)
    (χc : ContDiff ℝ 1 χ) (Sc : Continuous S)
    (wingI : IntervalIntegrable (fun x => |deriv χ x| *
      ((physicalKSHeightSlope φ hφ t x-wing x)^2+(wing x-S x)^2)) volume c d)
    (cap : ∀ x∈Icc c d,deriv χ x≠0 →
      |S x-zₜ|≤B ∧ |physicalKSHeightSlope φ hφ t x-S x|≤C) :
    let U := physicalKSHeightSlope φ hφ t
    let V := fun x => U x-S x
    (∫ x in c..d,deriv χ x*(V x)^2*((S x-zₜ)/2+V x/3))≤
      (B+2*C/3)*(∫ x in c..d,|deriv χ x| *((U x-wing x)^2+(wing x-S x)^2)) := by
  intro U V
  have Vc := (physicalKSHeightSlope_space_contDiff_four φ hφ tp).continuous.sub Sc
  have c1 := χc.continuous_deriv (by norm_num)
  have flux : Continuous (fun x => deriv χ x*(V x)^2*((S x-zₜ)/2+V x/3)) :=
    (c1.mul (Vc.pow 2)).mul (((Sc.sub continuous_const).div_const _).add (Vc.div_const _))
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (μ:=volume) cd (flux.intervalIntegrable c d) (wingI.const_mul _)
  intro x hx
  by_cases zero : deriv χ x=0
  · simp [zero]
  · have Cx := cap x hx zero
    have expo : |(S x-zₜ)/2+V x/3|≤B/2+C/3 := by
      refine (abs_add_le ..).trans ?_
      rw [abs_div,abs_div,abs_of_pos (by norm_num : 0<(2:ℝ)),abs_of_pos (by norm_num : 0<(3:ℝ))]
      exact add_le_add (div_le_div_of_nonneg_right Cx.1 (by norm_num))
        (div_le_div_of_nonneg_right Cx.2 (by norm_num))
    have v2 : (V x)^2≤2*((U x-wing x)^2+(wing x-S x)^2) := by
      dsimp only [V]
      nlinarith only [sq_nonneg ((U x-wing x)-(wing x-S x))]
    calc
      _ ≤ |deriv χ x*(V x)^2*((S x-zₜ)/2+V x/3)| := le_abs_self _
      _ = |deriv χ x| *(V x)^2*|(S x-zₜ)/2+V x/3| := by
        rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (V x))]
      _ ≤ |deriv χ x| *(2*((U x-wing x)^2+(wing x-S x)^2))*(B/2+C/3) :=
        mul_le_mul (mul_le_mul_of_nonneg_left v2 (abs_nonneg _)) expo
          (abs_nonneg _) (by positivity)
      _ = _ := by ring

end KS.Stability
