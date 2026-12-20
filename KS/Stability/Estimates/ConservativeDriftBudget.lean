import KS.Stability.Clamped.DaviesInterpolation

open Set MeasureTheory
namespace KS.Stability

/-- Conservative drift after one integration by parts. The amplitude cap
uses k³; the output is k⁴ times mass plus one quarter of dissipation. -/
theorem conservative_drift_budget (w Y U : ℝ → ℝ) (hw : ContDiff ℝ 1 w)
    (hy : ContDiff ℝ 2 Y) (hU : Continuous U) (k : ℝ) (hk : 1 ≤ k)
    {a b : ℝ} (hab : a ≤ b) (ha : Y a = 0) (hb : Y b = 0)
    (hw₀ : ∀ x ∈ Icc a b, 0 ≤ w x) (hlog : ∀ x ∈ Icc a b, |deriv w x| ≤ w x)
    (hcap : ∀ x ∈ Icc a b, |U x| ≤ k^3) :
    (∫ x in a..b, U x*Y x*(deriv w x*Y x + w x*deriv Y x)) ≤
      (∫ x in a..b, w x*(deriv (deriv Y) x)^2)/4 + 3*k^4*(∫ x in a..b, w x*(Y x)^2) := by
  let G := fun x => w x*(deriv Y x)^2
  let E := fun x => w x*(Y x)^2
  let D := fun x => w x*(deriv (deriv Y) x)^2
  have hk₀ := zero_lt_one.trans_le hk
  have hwd := hw.continuous_deriv (by decide)
  have hyd := hy.continuous_deriv (by decide)
  have hy2 := (show ContDiff ℝ 1 (deriv Y) from hy.deriv').continuous_deriv (by decide)
  have ce : Continuous E := hw.continuous.mul (hy.continuous.pow 2)
  have cg : Continuous G := hw.continuous.mul (hyd.pow 2)
  have cd : Continuous D := hw.continuous.mul (hy2.pow 2)
  have H (x : ℝ) (hx : x ∈ Icc a b) :
      U x*Y x*(deriv w x*Y x+w x*deriv Y x) ≤ (k^3+k^4/2)*E x+(k^2/2)*G x := by
    have A : U x*deriv w x ≤ k^3*w x := (le_abs_self (U x*deriv w x)).trans (by rw [abs_mul]; exact mul_le_mul (hcap x hx) (hlog x hx) (abs_nonneg _) (by positivity))
    have B : U x*Y x*deriv Y x ≤ k^3 * |Y x| * |deriv Y x| := (le_abs_self (U x*Y x*deriv Y x)).trans (by
      rw [abs_mul,abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hcap x hx) (abs_nonneg _)) (abs_nonneg _))
    have B₁ := sq_nonneg (k^2*|Y x|-k*|deriv Y x|)
    rw [sub_sq,mul_pow,mul_pow,sq_abs,sq_abs] at B₁
    have B₂ : U x*Y x*deriv Y x ≤ (k^4*(Y x)^2+k^2*(deriv Y x)^2)/2 := by nlinarith only [B,B₁]
    dsimp only [E,G]
    nlinarith only [mul_le_mul_of_nonneg_right A (sq_nonneg (Y x)),mul_le_mul_of_nonneg_right B₂ (hw₀ x hx)]
  have hi {p : ℝ → ℝ} (h : Continuous p) := h.intervalIntegrable (μ := volume) a b
  have H₁ := intervalIntegral.integral_mono_on hab
    (hi ((hU.mul hy.continuous).mul ((hwd.mul hy.continuous).add (hw.continuous.mul hyd))))
    (hi ((continuous_const.mul ce).add (continuous_const.mul cg))) H
  simp only [Pi.mul_apply,Pi.add_apply] at H₁
  rw [intervalIntegral.integral_add (f := fun x => (k^3+k^4/2)*E x) (g := fun x => (k^2/2)*G x) (hi (continuous_const.mul ce)) (hi (continuous_const.mul cg)),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at H₁
  let ε := (2*k^2)⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hI := davies_interpolation w Y hw hy hab ha hb hε hw₀ (L := 1) (fun x hx => by simpa using hlog x hx)
  change (∫ x in a..b, G x) ≤ _ at hI
  have he (x : ℝ) : ε*w x*(deriv (deriv Y) x)^2+(ε⁻¹+(1:ℝ)^2)*w x*(Y x)^2 =
       ε*D x+(2*k^2+1)*E x := by simp [ε,D,E,mul_assoc]
  simp_rw [he] at hI
  rw [intervalIntegral.integral_add (f := fun x => ε*D x) (g := fun x => (2*k^2+1)*E x) (hi (continuous_const.mul cd)) (hi (continuous_const.mul ce)),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hI
  have h := mul_le_mul_of_nonneg_left hI (show 0 ≤ k^2/2 by positivity)
  have heq : k^2/2*ε=1/4 := by dsimp [ε]; field_simp; norm_num
  rw [mul_add,← mul_assoc,heq] at h
  have hmass : 0 ≤ ∫ x in a..b, E x := intervalIntegral.integral_nonneg hab (fun x hx => mul_nonneg (hw₀ x hx) (sq_nonneg _))
  have hk3 : k^3 ≤ k^4 := by simpa only [mul_one,← pow_succ] using mul_le_mul_of_nonneg_left hk (pow_nonneg hk₀.le 3)
  have hk2 : k^2 ≤ k^4 := by nlinarith only [sq_nonneg (k^2-1),show 1 ≤ k^2 by nlinarith only [hk,sq_nonneg (k-1)]]
  change _ ≤ (∫ x in a..b,D x)/4+3*k^4*(∫ x in a..b,E x)
  nlinarith only [H₁,h,mul_le_mul_of_nonneg_right hk3 hmass,mul_le_mul_of_nonneg_right hk2 hmass]

end KS.Stability
