import KS.Stability.Localization.LateBoxMasses
open Set MeasureTheory Filter
namespace KS.Stability
/-- Integrated signed square-entropy error with all derivatives transferred
onto the compact test or the controlled second jet. No bound on a first
or third jet is used in the vanishing-viscosity estimate. -/
theorem local_entropy_positive_error {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (u d q q₂ q₄ : Z → ℝ) (s η M A : ℝ)
    (hs : 0<s) (he : 0≤η) (hM : 0≤M)
    (test : ∀ᵐ z ∂μ,0≤q z ∧ q z≤M ∧ |q₂ z|≤M ∧ |q₄ z|≤M)
    (I : Integrable (fun z => (u z)^2+s^2*(d z)^2) μ)
    (budget : (∫ z,(u z)^2+s^2*(d z)^2 ∂μ)≤A)
    (ie : Integrable (fun z => -s^2*q z*(d z)^2-(2*s^2*q₂ z+η*q z)*u z*d z+s^2*q₄ z*(u z)^2/2) μ) :
    (∫ z,-s^2*q z*(d z)^2-(2*s^2*q₂ z+η*q z)*u z*d z+s^2*q₄ z*(u z)^2/2 ∂μ)≤
      M*(2*s+η/s+s^2)*A := by
  let k := M*(2*s+η/s+s^2)
  have kp : 0≤k := by dsimp [k]; positivity
  have P (x y : ℝ) : |x*y|≤x^2+y^2 := by
    rw [abs_mul]; nlinarith only [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y,sq_nonneg x,sq_nonneg y]
  have dom : ∀ᵐ z ∂μ,-s^2*q z*(d z)^2-(2*s^2*q₂ z+η*q z)*u z*d z+s^2*q₄ z*(u z)^2/2≤
      k*((u z)^2+s^2*(d z)^2) := by
    filter_upwards [test] with z h
    let x := u z
    let y := s*d z
    let v := x^2+y^2
    have vp : 0≤v := by dsimp [v]; positivity
    have mix : |x*y|≤v := P x y
    have qabs : |q z|≤M := by simpa only [abs_of_nonneg h.1] using h.2.1
    have price (b : ℝ) (hb : |b|≤M) : -(b*(x*y))≤M*v :=
      (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul hb mix (abs_nonneg _) hM)
    have T := mul_le_mul_of_nonneg_left (price _ h.2.2.1) (show 0≤2*s by positivity)
    have H := mul_le_mul_of_nonneg_left (price _ qabs) (div_nonneg he hs.le)
    have F := mul_le_mul_of_nonneg_right ((le_abs_self _).trans h.2.2.2) (sq_nonneg x)
    have cost : -(s^2*q z*(d z)^2)≤0 := neg_nonpos.mpr (mul_nonneg (mul_nonneg (sq_nonneg s) h.1) (sq_nonneg _))
    have D := mul_le_mul_of_nonneg_left F (sq_nonneg s)
    have zero := mul_nonneg (mul_nonneg (sq_nonneg s) hM) (sq_nonneg y)
    have W : -(2*s^2*q₂ z+η*q z)*u z*d z =
        2*s*(-(q₂ z*(x*y)))+(η/s)*(-(q z*(x*y))) := by
      dsimp only [x,y]; field_simp [hs.ne']; ring
    have V : (u z)^2+s^2*(d z)^2=v := by dsimp [v,x,y]; ring
    rw [V]
    change -s^2*q z*(d z)^2-(2*s^2*q₂ z+η*q z)*u z*d z+s^2*q₄ z*x^2/2≤k*v
    rw [sub_eq_add_neg,show -((2*s^2*q₂ z+η*q z)*u z*d z)=-(2*s^2*q₂ z+η*q z)*u z*d z by ring,W]
    have rem : s^2*q₄ z*x^2/2 ≤ s^2*M*v := by
      dsimp only [v]; nlinarith only [D,zero,mul_nonneg (mul_nonneg (sq_nonneg s) hM) (sq_nonneg x)]
    dsimp only [k]; linarith only [cost,T,H,rem]
  have out := integral_mono_ae ie (I.const_mul k) dom
  rw [integral_const_mul] at out
  exact out.trans (mul_le_mul_of_nonneg_left budget kp)

end KS.Stability

