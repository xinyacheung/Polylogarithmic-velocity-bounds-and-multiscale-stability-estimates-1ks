import KS.Stability.Clamped.WeightForm

open Set MeasureTheory
namespace KS.Stability

/-- Weighted IBP on each physical cutoff rectangle, uniform in its size
and in the height of the truncated exponential. -/
theorem davies_interpolation (w Y : ℝ → ℝ) (hw : ContDiff ℝ 1 w) (hY : ContDiff ℝ 2 Y)
    {a b L ε : ℝ} (hab : a ≤ b) (ha : Y a = 0) (hb : Y b = 0) (he : 0 < ε)
    (hp : ∀ x ∈ Icc a b, 0 ≤ w x) (hlog : ∀ x ∈ Icc a b, |deriv w x| ≤ L*w x) :
    (∫ x in a..b, w x*(deriv Y x)^2) ≤
      ∫ x in a..b, ε*w x*(deriv (deriv Y) x)^2+(ε⁻¹+L^2)*w x*(Y x)^2 := by
  let G := fun x => w x*(deriv Y x)^2
  let F := fun x => w x*Y x*deriv Y x
  let J := fun x => (deriv w x*Y x+w x*deriv Y x)*deriv Y x+w x*Y x*deriv (deriv Y) x
  let D := fun x => ε*w x*(deriv (deriv Y) x)^2+(ε⁻¹+L^2)*w x*(Y x)^2
  have hw₁ := hw.continuous_deriv (by decide)
  have hy₁ := hY.continuous_deriv (by decide)
  have h₂ : ContDiff ℝ 1 (deriv Y) := hY.deriv'
  have hy₂ := h₂.continuous_deriv (by decide)
  have hG : Continuous G := hw.continuous.mul (hy₁.pow 2)
  have hJ : Continuous J := (((hw₁.mul hY.continuous).add (hw.continuous.mul hy₁)).mul hy₁).add
    ((hw.continuous.mul hY.continuous).mul hy₂)
  have hD : Continuous D := ((continuous_const.mul hw.continuous).mul (hy₂.pow 2)).add
    ((continuous_const.mul hw.continuous).mul (hY.continuous.pow 2))
  have hF (x : ℝ) : HasDerivAt F (J x) x :=
    ((((hw.differentiable (by decide) x).hasDerivAt).mul ((hY.differentiable (by decide) x).hasDerivAt)).mul
      ((h₂.differentiable (by decide) x).hasDerivAt))
  have hf : (∫ x in a..b, J x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (hJ.intervalIntegrable _ _)]
    simp [F,ha,hb]
  have H (x : ℝ) (hx : x ∈ Icc a b) : G x ≤ D x+2*J x := by
    have H₁ := mul_le_mul_of_nonneg_right (hlog x hx) (abs_nonneg (Y x*deriv Y x))
    have HB := neg_le_abs (deriv w x*(Y x*deriv Y x))
    rw [abs_mul] at HB
    rw [abs_mul] at H₁ HB
    have h₁ : 2 * L * abs (Y x) * abs (deriv Y x) ≤ L^2*(Y x)^2+(deriv Y x)^2 := by
      have hh := sq_nonneg (L * abs (Y x) - abs (deriv Y x))
      rw [sub_sq,mul_pow,sq_abs,sq_abs] at hh
      linarith
    have h₂' : -2*Y x*deriv (deriv Y) x ≤ ε*(deriv (deriv Y) x)^2+ε⁻¹*(Y x)^2 := by
      apply (mul_le_mul_iff_right₀ he).mp
      field_simp
      nlinarith only [sq_nonneg (Y x+ε*deriv (deriv Y) x)]
    dsimp only [G,D,J]
    linarith only [H₁,HB,mul_le_mul_of_nonneg_left h₁ (hp x hx),
      mul_le_mul_of_nonneg_left h₂' (hp x hx)]
  have h := intervalIntegral.integral_mono_on (μ := volume) hab (hG.intervalIntegrable _ _)
    ((hD.add (continuous_const.mul hJ)).intervalIntegrable _ _) H
  change (∫ x in a..b, G x) ≤ ∫ x in a..b, D x + 2*J x at h
  have hi : IntervalIntegrable (fun x => 2*J x) volume a b :=
    (continuous_const.mul hJ).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hD.intervalIntegrable _ _) hi, intervalIntegral.integral_const_mul,
    hf,mul_zero,add_zero] at h
  exact h

end KS.Stability