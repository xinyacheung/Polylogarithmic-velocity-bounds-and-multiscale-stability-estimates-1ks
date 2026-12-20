import KS.Stability.Reverse.JointLocalSixPhysical

open Set

namespace KS.Stability

/-- All six physical jets on the inner rectangle use the same
Galilean background and the same amplitude on its expanded true past. -/
theorem reverse_joint_six_galilean_wide :
    ∃ B ≥ 1, ∀ (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (p s : ℝ)
      {a b u v r : ℝ}, 0 < r → r^2 ≤ 1 → 0 < a-6*r^4 →
      (∀ t ∈ Icc (a-6*r^4) b, ∀ x ∈ Icc (u-12*r) (v+12*r),
        |physicalKSGalileanVelocity φ hφ p s t x| ≤ (r^3)⁻¹) →
      ∀ t ∈ Icc a b, ∀ x ∈ Icc u v, ∀ j ∈ Icc (1 : ℕ) 6,
        |iteratedDeriv j (physicalKSHeightSlope φ hφ t) (x+p*(t-s))| ≤ B/r^(j+3) := by
  obtain ⟨B,hB,HB⟩ := reverse_joint_six_local_jets_galilean_past
  refine ⟨B,hB,?_⟩
  intro φ hφ p s a b u v r hr hr₁ htime hAmp t ht x hx j hj
  have htime' : 0 < t-6*r^4 := htime.trans_le (sub_le_sub_right ht.1 _)
  have hScope (τ : ℝ) (hτ : τ ∈ Icc (-6 : ℝ) 0) (z : ℝ) (hz : z ∈ Icc (-12 : ℝ) 12) :
      r^3*|physicalKSHeightSlope φ hφ (t+r^4*τ) ((x+p*(t-s))+r*z+p*(r^4*τ))-p| ≤ 1 := by
    have ht' : t+r^4*τ ∈ Icc (a-6*r^4) b := ⟨by
      nlinarith only [ht.1,mul_le_mul_of_nonneg_left hτ.1 (pow_nonneg hr.le 4)],
      by nlinarith only [ht.2,mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hr.le 4) hτ.2]⟩
    have hx' : x+r*z ∈ Icc (u-12*r) (v+12*r) := ⟨by
      nlinarith only [hx.1,mul_le_mul_of_nonneg_left hz.1 hr.le],
      by nlinarith only [hx.2,mul_le_mul_of_nonneg_left hz.2 hr.le]⟩
    have H := hAmp _ ht' _ hx'
    unfold physicalKSGalileanVelocity at H
    rw [show (x+p*(t-s))+r*z+p*(r^4*τ) = (x+r*z)+p*((t+r^4*τ)-s) by ring]
    have I := mul_le_mul_of_nonneg_left H (pow_nonneg hr.le 3)
    exact I.trans_eq (mul_inv_cancel₀ (by positivity : 0 < r^3).ne')
  have H := HB φ hφ p t (x+p*(t-s)) r hr hr₁ htime' hScope
  exact H j hj


/-- Half the natural radius fits six cutoff delays inside the already
available four-age, eight-width protected box. The fixed factor 512
covers every order through six, independently of the hierarchy. -/
theorem reverse_joint_six_galilean_existing_box :
    ∃ B ≥ 1, ∀ (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (p s : ℝ)
      {a b u v r : ℝ}, 0 < r → r^2 ≤ 1 → 0 < a-4*r^4 →
      (∀ t ∈ Icc (a-4*r^4) b, ∀ x ∈ Icc (u-8*r) (v+8*r),
        |physicalKSGalileanVelocity φ hφ p s t x| ≤ (r^3)⁻¹) →
      ∀ t ∈ Icc a b, ∀ x ∈ Icc u v, ∀ j ∈ Icc (1 : ℕ) 6,
        |iteratedDeriv j (physicalKSHeightSlope φ hφ t) (x+p*(t-s))| ≤ B/r^(j+3) := by
  obtain ⟨B,hB,H⟩ := reverse_joint_six_galilean_wide
  refine ⟨512*B,by linarith,?_⟩
  intro φ hφ p s a b u v r rp r1 age amp t ht x hx j hj
  have pos : 0<r/2 := by positivity
  have past : a-4*r^4≤a-6*(r/2)^4 := by nlinarith only [pow_nonneg rp.le 4]
  have sub : ∀ t∈Icc (a-6*(r/2)^4) b, ∀ x∈Icc (u-12*(r/2)) (v+12*(r/2)),
      |physicalKSGalileanVelocity φ hφ p s t x|≤((r/2)^3)⁻¹ := by
    intro w hw z hz
    refine (amp w ⟨past.trans hw.1,hw.2⟩ z ⟨by linarith only [hz.1,rp],by linarith only [hz.2,rp]⟩).trans ?_
    apply inv_anti₀ (pow_pos pos 3)
    exact pow_le_pow_left₀ pos.le (by linarith) 3
  have h := H φ hφ p s pos (by nlinarith only [r1,sq_nonneg r]) (age.trans_le past) sub t ht x hx j hj
  have jp : j+3≤9 := by have := hj.2; omega
  have coef : (2:ℝ)^(j+3)≤512 := (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) jp).trans_eq (by norm_num)
  refine h.trans ?_
  rw [div_pow,div_div_eq_mul_div]
  exact div_le_div_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left coef (zero_le_one.trans hB)]) (pow_nonneg rp.le _)

end KS.Stability
