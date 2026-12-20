import KS.Stability.Localization.GibbsTestPassage
namespace KS.Stability
/-- Uniform pricing of the two centered polynomial current coefficients.
All dependence on the slope of the test is fixed before the approximation. -/
theorem local_centered_gibbs_coefficient_price (p K : ℝ) (kp : 0≤K) :
    ∃ M : ℝ,0≤M ∧ K≤M ∧ ∀ v c : ℝ,|c|≤K →
    (|c*1|≤M*(1+v^2) ∧ |c*p|≤M*(1+|v|^3)) ∧
    (|c*(v^2/2)|≤M*(1+v^2) ∧ |c*(p*(v^2/2)+v^3/3)|≤M*(1+|v|^3)) := by
  let M := K*(1+|p|)
  have mp : 0≤M := mul_nonneg kp (by positivity)
  have km : K≤M := by dsimp [M]; nlinarith only [mul_nonneg kp (abs_nonneg p)]
  refine ⟨M,mp,km,?_⟩
  intro v c hc
  have v3 : 0≤|v|^3 := by positivity
  have vs : v^2≤1+|v|^3 := by
    rcases le_or_gt |v| 1 with h|h
    · have h2 := pow_le_pow_left₀ (abs_nonneg v) h 2
      rw [sq_abs,one_pow] at h2
      linarith
    · have H := mul_le_mul_of_nonneg_left h.le (sq_nonneg |v|)
      nlinarith only [H,sq_abs v]
  have C : |c*p|≤M := by rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hc (abs_nonneg p)).trans (by dsimp [M]; linarith)
  refine ⟨⟨by rw [mul_one]; nlinarith only [hc,km,mul_nonneg mp (sq_nonneg v)],
    by nlinarith only [C,mul_nonneg mp v3]⟩,⟨?_,?_⟩⟩
  · rw [abs_mul,abs_of_nonneg (by positivity : 0≤v^2/2)]
    exact (mul_le_mul_of_nonneg_right (hc.trans km) (by positivity)).trans (mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg v]) mp)
  · rw [abs_mul]
    have H := abs_add_le (p*(v^2/2)) (v^3/3)
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤v^2/2),abs_div,abs_pow,abs_of_nonneg (by norm_num : (0:ℝ)≤3)] at H
    have cap : |p*(v^2/2)+v^3/3|≤(1+|p|)*(1+|v|^3) := by
      nlinarith only [H,mul_le_mul_of_nonneg_left vs (abs_nonneg p),v3,mul_nonneg (abs_nonneg p) (sq_nonneg v)]
    exact (mul_le_mul hc cap (abs_nonneg _) kp).trans_eq (by dsimp only [M]; ring)
end KS.Stability