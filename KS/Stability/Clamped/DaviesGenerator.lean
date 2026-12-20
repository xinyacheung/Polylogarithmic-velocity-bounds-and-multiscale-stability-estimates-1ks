import KS.Stability.Clamped.DaviesInterpolation

open Set MeasureTheory
namespace KS.Stability

/-- Spatial estimate for the actual fourth-order KS generator with drift.
Half the weighted second-derivative dissipation remains available. -/
theorem davies_generator (w Y U : ℝ → ℝ)
    (hw : ContDiff ℝ 4 w) (hy : ContDiff ℝ 4 Y) (hu : ContDiff ℝ 1 U)
    {a b L K V : ℝ} (hab : a ≤ b) (hK : 0 < K)
    (ha : Y a = 0) (hb : Y b = 0) (ha' : deriv Y a = 0) (hb' : deriv Y b = 0)
    (hw₀ : ∀ x ∈ Icc a b, 0 ≤ w x) (hL : ∀ x ∈ Icc a b, |deriv w x| ≤ L*w x)
    (hk : ∀ x ∈ Icc a b, w x+2*iteratedDeriv 2 w x ≤ K*w x)
    (hv : ∀ x ∈ Icc a b, deriv (w*U) x-iteratedDeriv 4 w x-iteratedDeriv 2 w x ≤ 2*V*w x) :
    (∫ x in a..b, w x*Y x*(-iteratedDeriv 4 Y x-iteratedDeriv 2 Y x-U x*deriv Y x)) +
      (∫ x in a..b, w x*(iteratedDeriv 2 Y x)^2)/2 ≤
      (K*(2*K+L^2)+V)*(∫ x in a..b, w x*(Y x)^2) := by
  let d := fun x => w x*(iteratedDeriv 2 Y x)^2
  let g := fun x => w x*(deriv Y x)^2
  let n := fun x => w x*(Y x)^2
  let j := fun x => -w x*(iteratedDeriv 2 Y x)^2+(w x+2*iteratedDeriv 2 w x)*(deriv Y x)^2+
    (deriv (w*U) x-iteratedDeriv 4 w x-iteratedDeriv 2 w x)*(Y x)^2/2
  have hd : Continuous d := hw.continuous.mul ((hy.continuous_iteratedDeriv 2 (by decide)).pow 2)
  have hg : Continuous g := hw.continuous.mul ((hy.continuous_deriv (by decide)).pow 2)
  have hn : Continuous n := hw.continuous.mul (hy.continuous.pow 2)
  have hj : Continuous j := by
    have hwu : ContDiff ℝ 1 (w*U) := (hw.of_le (by decide)).mul hu
    have H := hwu.continuous_deriv (by decide)
    have W₂ := hw.continuous_iteratedDeriv 2 (by decide)
    have W₄ := hw.continuous_iteratedDeriv 4 (by decide)
    have Y₂ := hy.continuous_iteratedDeriv 2 (by decide)
    have Y₁ := hy.continuous_deriv (by decide)
    exact ((hw.continuous.neg.mul (Y₂.pow 2)).add
      ((hw.continuous.add (continuous_const.mul W₂)).mul (Y₁.pow 2))).add
      ((((H.sub W₄).sub W₂).mul (hy.continuous.pow 2)).div_const 2)
  have hjp (x : ℝ) (hx : x ∈ Icc a b) : j x ≤ -d x+K*g x+V*n x := by
    dsimp [j,d,g,n]
    linarith only [mul_le_mul_of_nonneg_right (hk x hx) (sq_nonneg (deriv Y x)),
      mul_le_mul_of_nonneg_right (hv x hx) (sq_nonneg (Y x))]
  have H := intervalIntegral.integral_mono_on (μ := volume) hab (hj.intervalIntegrable _ _)
    (((hd.neg.add (continuous_const.mul hg)).add (continuous_const.mul hn)).intervalIntegrable _ _) hjp
  change (∫ x in a..b, j x) ≤ ∫ x in a..b, -d x + K*g x + V*n x at H
  have hi {p : ℝ → ℝ} (hp : Continuous p) : IntervalIntegrable p volume a b := hp.intervalIntegrable _ _
  rw [intervalIntegral.integral_add (f := fun x => -d x + K*g x) (g := fun x => V*n x) (hi (hd.neg.add (continuous_const.mul hg))) (hi (continuous_const.mul hn)),
    intervalIntegral.integral_add (f := fun x => -d x) (g := fun x => K*g x) (hi hd.neg) (hi (continuous_const.mul hg)),intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at H
  have hI := davies_interpolation w Y (hw.of_le (by decide)) (hy.of_le (by decide)) hab ha hb
    (inv_pos.mpr (show 0 < 2*K by positivity)) hw₀ hL
  have he (x : ℝ) : (2*K)⁻¹*w x*(deriv (deriv Y) x)^2+((2*K)⁻¹⁻¹+L^2)*w x*(Y x)^2 =
      (2*K)⁻¹*d x+(2*K+L^2)*n x := by simp [d,n,iteratedDeriv_succ,mul_assoc]
  simp_rw [he] at hI
  rw [intervalIntegral.integral_add (f := fun x => (2*K)⁻¹*d x) (g := fun x => (2*K+L^2)*n x) (hi (continuous_const.mul hd)) (hi (continuous_const.mul hn)),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hI
  have HH := mul_le_mul_of_nonneg_left hI hK.le
  change K*(∫ x in a..b, g x) ≤ _ at HH
  have heK : K*(2*K)⁻¹ = 1/2 := by field_simp
  rw [mul_add,← mul_assoc,heK] at HH
  rw [clamped_weight_form w Y U hw hy hu a b ha hb ha' hb']
  change (∫ x in a..b, j x) + (∫ x in a..b, d x)/2 ≤ _*(∫ x in a..b, n x)
  linarith only [H,HH]

end KS.Stability