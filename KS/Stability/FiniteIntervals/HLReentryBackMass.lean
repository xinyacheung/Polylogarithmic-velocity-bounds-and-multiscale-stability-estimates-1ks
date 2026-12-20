import KS.Stability.FiniteIntervals.HLFirstUnitActualFrame
open Set MeasureTheory SchwartzMap
namespace KS.Stability
/-- Pull a genuine terminal unit ball back to the original protected units. -/
theorem finite_HL_reentry_back_mass (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p s X r k B : ℝ) (kp : 0<k) :
    let V := physicalKSNormalizedVelocity φ hφ p s X r 0
    let U := physicalKSNormalizedVelocity φ hφ p s X (r/k) 0
    (∫ y in -B..B,(U y)^2)≤1 → (∫ x in -(B/k)..B/k,(V x)^2)≤k^5 := by
  intro V U one
  have cmp (y : ℝ) : U y=(k^3)⁻¹*V (k⁻¹*y) := by
    dsimp only [U,V,physicalKSNormalizedVelocity]; simp only [mul_zero,add_zero]
    rw [show r/k*y=r*(k⁻¹*y) by ring]; rw [div_pow]; ring
  have square (y : ℝ) : (U y)^2=(k^6)⁻¹*(V (k⁻¹*y))^2 := by rw [cmp,mul_pow,inv_pow,←pow_mul]
  simp only [square,intervalIntegral.integral_const_mul] at one
  have cv := intervalIntegral.integral_comp_mul_left (fun x => (V x)^2) (a:= -B) (b:=B) (inv_ne_zero kp.ne')
  rw [cv,inv_inv,smul_eq_mul,show k⁻¹*(-B)= -(B/k) by ring,show k⁻¹*B=B/k by ring,←mul_assoc] at one
  have scale : (k^6)⁻¹*k=(k^5)⁻¹ := by field_simp [kp.ne']
  rw [scale,←div_eq_inv_mul] at one
  simpa using (div_le_iff₀ (pow_pos kp 5)).mp one
end KS.Stability
