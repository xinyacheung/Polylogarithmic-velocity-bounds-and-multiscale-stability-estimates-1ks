import KS.Stability.FiniteIntervals.HLHeightOscillation
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability
/-- Spatial height oscillation of the true solution in natural units.
Short spans use the true velocity cap; longer spans use the estimated
physical mean. A fixed Galilean slope is subtracted at both endpoints. -/
theorem finite_HL_physical_height_oscillation (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch t c ρ a b L s A : ℝ)
    (ht : 0<t) (hρ : 0<ρ) (hL : 1≤L) (width : b-a≤L) (hA : 0≤A)
    (speed : |s|≤(ρ^3)⁻¹)
    (cap : ∀ z∈Icc a b,|physicalKSGalileanVelocity φ hφ p epoch t (c+ρ*z)|≤(ρ^3)⁻¹) :
    let H := physicalKSGalileanHeight φ hφ p epoch t
    (∀ x∈Icc a b,∀ y∈Icc a b,1≤y-x →
      ρ^3 * |(H (c+ρ*y)-H (c+ρ*x))/(ρ*(y-x))-s|≤
        A*((y-x)^(-(1/4:ℝ))+L^(-(6/25:ℝ)))) →
    ∀ x∈Icc a b,∀ y∈Icc a b,
      ρ^2 * |(H (c+ρ*y)-H (c+ρ*x))-s*(ρ*(y-x))|≤max 2 (2*A)*L^(19/25:ℝ) := by
  intro H mean
  let F := fun z : ℝ => ρ^2*H (c+ρ*z)
  let S := ρ^3*s
  have diff (x y : ℝ) : F y-F x-S*(y-x)=
      ρ^2*((H (c+ρ*y)-H (c+ρ*x))-s*(ρ*(y-x))) := by dsimp [F,S]; ring
  have deriv (z : ℝ) : HasDerivAt F (ρ^3*physicalKSGalileanVelocity φ hφ p epoch t (c+ρ*z)) z := by
    have ch : HasDerivAt (fun w : ℝ => c+ρ*w) ρ z := by
      simpa using ((hasDerivAt_id z).const_mul ρ).const_add c
    have chain := ((hasDerivAt_physicalKSGalileanHeight_space φ hφ p epoch t (c+ρ*z) ht).comp z ch).const_mul (ρ^2)
    convert chain using 1 <;> try rfl
    ring
  have unit (z : ℝ) (hz : z∈Icc a b) : ‖ρ^3*physicalKSGalileanVelocity φ hφ p epoch t (c+ρ*z)‖≤1 := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos hρ _)]
    exact (mul_le_mul_of_nonneg_left (cap z hz) (pow_nonneg hρ.le _)).trans (by rw [mul_inv_cancel₀ (pow_ne_zero _ hρ.ne')])
  have sunit : |S|≤1 := by
    dsimp [S]; rw [abs_mul,abs_of_pos (pow_pos hρ _)]
    exact (mul_le_mul_of_nonneg_left speed (pow_nonneg hρ.le _)).trans (by rw [mul_inv_cancel₀ (pow_ne_zero _ hρ.ne')])
  have tiny (x : ℝ) (hx : x∈Icc a b) (y : ℝ) (hy : y∈Icc a b) (lt : 0<y-x) (_ : y-x≤1) :
      |F y-F x-S*(y-x)|≤2*(y-x) := by
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z (_ : z∈Icc a b) => (deriv z).hasDerivWithinAt) unit (convex_Icc a b) hx hy
    simp only [Real.norm_eq_abs,one_mul,abs_of_pos lt] at H
    have T := abs_sub (F y-F x) (S*(y-x))
    rw [abs_mul,abs_of_pos lt] at T
    linarith only [H,T,mul_le_mul_of_nonneg_right sunit lt.le]
  have med (x : ℝ) (hx : x∈Icc a b) (y : ℝ) (hy : y∈Icc a b) (lt : 1≤y-x) :
      |(F y-F x)/(y-x)-S|≤A*((y-x)^(-(1/4:ℝ))+L^(-(6/25:ℝ))) := by
    have id : (F y-F x)/(y-x)-S=ρ^3*((H (c+ρ*y)-H (c+ρ*x))/(ρ*(y-x))-s) := by
      dsimp [F,S]; field_simp [hρ.ne',(zero_lt_one.trans_le lt).ne']
    rw [id,abs_mul,abs_of_pos (pow_pos hρ _)]
    exact mean x hx y hy lt
  intro x hx y hy
  have bound := finite_HL_height_oscillation hL width hA (by norm_num : (0:ℝ)≤2) tiny med x hx y hy
  rwa [diff,abs_mul,abs_of_nonneg (sq_nonneg _)] at bound
end KS.Stability
