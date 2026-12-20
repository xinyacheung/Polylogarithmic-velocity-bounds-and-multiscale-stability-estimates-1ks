import KS.Stability.Clamped.PhysicalUniformEnergy
open Set MeasureTheory
open scoped NNReal
namespace KS.Stability

/-- On one finite window unweight the true finite-section estimates.
The constants apply to all sections of that same physical window. -/
theorem unweight_clamped_dissipation {T k D I : ℝ} (hT : 0 ≤ T) (hD : 0 < D)
    (d E J : ℝ → ℝ) (hd : ∀ t ∈ Icc 0 T,0 < d t ∧ d t ≤ D)
    (hE : ∀ t ∈ Icc 0 T,0 ≤ E t) (hJ : ∀ t ∈ Icc 0 T,0 ≤ J t)
    (hj : IntervalIntegrable J volume 0 T)
    (hg : IntervalIntegrable (fun r => Real.exp (-k*r)*((d r)⁻¹^4*J r)) volume 0 T)
    (h : ∀ t ∈ Icc 0 T,Real.exp (-k*t)*E t +
      (∫ r in (0:ℝ)..t,Real.exp (-k*r)*((d r)⁻¹^4*J r)) ≤ I) :
    (∀ t ∈ Icc 0 T,E t ≤ Real.exp (max k 0*T)*I) ∧
    (∫ r in (0:ℝ)..T,J r) ≤ D^4*Real.exp (max k 0*T)*I := by
  let K := max k 0*T
  have he (r : ℝ) (hr : r ∈ Icc 0 T) : k*r ≤ K :=
    mul_le_mul (le_max_left ..) hr.2 hr.1 (le_max_right ..)
  have hn (r : ℝ) (hr : r ∈ Icc 0 T) : 0 ≤ Real.exp (-k*r)*((d r)⁻¹^4*J r) :=
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity) (hJ r hr))
  constructor
  · intro t ht
    have H := h t ht
    have hi := intervalIntegral.integral_nonneg (μ := volume) ht.1
      (fun r hr => hn r ⟨hr.1,hr.2.trans ht.2⟩)
    have h1 : Real.exp (-K)*E t ≤ I := (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith [he t ht] : -K ≤ -k*t)) (hE t ht)).trans (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos K).le
    simpa [← mul_assoc,← Real.exp_add,K] using h2
  · have H := h T ⟨hT,le_rfl⟩
    have hP := mul_nonneg (Real.exp_pos (-k*T)).le (hE T ⟨hT,le_rfl⟩)
    let w := Real.exp (-K)*D⁻¹^4
    have hp (r : ℝ) (hr : r ∈ Icc 0 T) : w*J r ≤ Real.exp (-k*r)*((d r)⁻¹^4*J r) := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (hJ r hr)
      exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [he r hr]))
        (pow_le_pow_left₀ (inv_nonneg.mpr hD.le) (inv_anti₀ (hd r hr).1 (hd r hr).2) 4)
        (by positivity) (Real.exp_pos _).le
    have H' := intervalIntegral.integral_mono_on hT (hj.const_mul w) hg hp
    rw [intervalIntegral.integral_const_mul] at H'
    have htotal : w*(∫ r in (0:ℝ)..T,J r) ≤ I := by linarith
    have h2 := mul_le_mul_of_nonneg_left htotal (mul_nonneg (show 0 ≤ D^4 by positivity) (Real.exp_pos K).le)
    have id : D^4*Real.exp K*w=1 := by dsimp [w]; rw [Real.exp_neg]; field_simp
    simpa only [← mul_assoc,id,one_mul,K] using h2

end KS.Stability