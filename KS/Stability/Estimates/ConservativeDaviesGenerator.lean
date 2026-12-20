import KS.Stability.Estimates.ConservativeDriftBudget
import KS.Stability.Clamped.DaviesSigmoid

open Set MeasureTheory
namespace KS.Stability

/-- Conservative sharp-tail spatial estimate in either receiving direction.
The drift is only continuous; no derivative of its coefficient is charged. -/
theorem conservative_davies_generator (m o : ℝ) (hm : |m| = 1) (Y U : ℝ → ℝ)
    (hy : ContDiff ℝ 4 Y) (hU : Continuous U) (k : ℝ) (hk : 1 ≤ k)
    {a b : ℝ} (hab : a ≤ b) (ha : Y a = 0) (hb : Y b = 0)
    (ha' : deriv Y a = 0) (hb' : deriv Y b = 0)
    (hcap : ∀ x ∈ Icc a b, |U x| ≤ k^3) :
    let w := daviesWeight m o
    (∫ x in a..b, w x*Y x*(-iteratedDeriv 4 Y x-iteratedDeriv 2 Y x)) +
      (∫ x in a..b, U x*Y x*(deriv w x*Y x+w x*deriv Y x)) +
      (∫ x in a..b, w x*(iteratedDeriv 2 Y x)^2)/4 ≤ 29*k^4*(∫ x in a..b,w x*(Y x)^2) := by
  intro w
  obtain ⟨hw,hwj⟩ := davies_weight_caps m o
  have h₂ : m^2=1 := by rw [← sq_abs,hm]; norm_num
  have h₄ : m^4=1 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,h₂,one_pow]
  have hw₀ (x : ℝ) (_ : x ∈ Icc a b) : 0 ≤ w x := (hwj x).1.le
  have hlog (x : ℝ) (_ : x ∈ Icc a b) : |deriv w x| ≤ w x := by simpa only [hm,one_mul] using (hwj x).2.2.1
  have H := davies_generator w Y (0 : ℝ → ℝ) hw hy contDiff_const hab (show (0:ℝ) < 3 by norm_num)
    ha hb ha' hb' hw₀ (L := 1) (fun x hx => by simpa using hlog x hx) (V := 5) (by
      intro x _
      have h := (le_abs_self _).trans (hwj x).2.2.2.1
      rw [h₂,one_mul] at h
      linarith only [h]) (by
      intro x _
      have h := (neg_le_abs _).trans (hwj x).2.2.2.1
      have h' := (neg_le_abs _).trans (hwj x).2.2.2.2
      rw [h₂,one_mul] at h
      rw [h₄,mul_one] at h'
      simp only [mul_zero,deriv_zero,Pi.zero_apply]
      linarith only [h,h'])
  simp only [Pi.zero_apply,zero_mul,sub_zero] at H
  have J := conservative_drift_budget w Y U (hw.of_le (by decide)) (hy.of_le (by decide))
    hU k hk hab ha hb hw₀ hlog hcap
  have he : deriv (deriv Y) = iteratedDeriv 2 Y := by rw [iteratedDeriv_succ,iteratedDeriv_one]
  rw [he] at J
  have hmass : 0 ≤ ∫ x in a..b,w x*(Y x)^2 :=
    intervalIntegral.integral_nonneg hab (fun x hx => mul_nonneg (hw₀ x hx) (sq_nonneg _))
  have hs := mul_le_mul_of_nonneg_right (one_le_pow₀ hk (n := 4)) hmass
  nlinarith only [H,J,hs]

end KS.Stability