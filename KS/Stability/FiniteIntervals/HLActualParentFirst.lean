import KS.Stability.FiniteIntervals.HLFirstBirthLower
open Set MeasureTheory SchwartzMap
namespace KS.Stability
/-- First genuine terminal mass with the lower-comparison input discharged
for the original physical parent epoch and fixed protected birth interval. -/
theorem finite_HL_actual_parent_first :
    ∃ C J D : ℝ, 1≤C ∧ 1≤J ∧ 1≤D ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (p epoch s x₀ q r L l h A : ℝ), 0<r → r^2≤1 → 1≤L → 0<s-4*r^4 →
      l≤ -11 → 11≤h → |q|≤(r^3)⁻¹ → r^2*L≤L^(-(6/25:ℝ)) →
      let T := r^4*L
      let W := r*L
      let X := fun y => x₀+r*(L*y)
      let H := physicalKSGalileanHeight φ hφ p epoch
      (∀ t∈Icc (s-4*r^4) (s+2*T),∀ x∈Icc (X l-8*r) (X h+8*r),|physicalKSGalileanVelocity φ hφ p epoch t x|≤(r^3)⁻¹) →
      (∀ z∈Icc (X (-10)) (X 10),∀ w∈Icc (X (-10)) (X 10),
        r^2*|H s z-H s w-q*(z-w)|≤A*L^(19/25:ℝ)) →
      let B := 16*(6*max A D+2*(rayKernelCost 3+rayKernelCost 1))
      let child := x₀-q*(s-epoch)
      r^5*(∫ x in child-W/2..child+W/2,(physicalKSGalileanVelocity φ hφ (p+q) epoch (s+2*T) x)^2)≤
        32*C*(2*B+12*(16*J)^2)*L^(19/25:ℝ) := by
  obtain ⟨C,J,c1,j1,S⟩ := finite_HL_parent_first_slice
  obtain ⟨D,d1,lower⟩ := finite_HL_first_birth_lower
  refine ⟨C,J,D,c1,j1,d1,?_⟩
  intro φ hφ p epoch s x₀ q r L l h A hr hr₁ hL past hl hh hq anti T W X H cap osc B child
  have lp := zero_lt_one.trans_le hL
  have wp : 0<W := mul_pos hr lp
  have xeq (y : ℝ) : X y=x₀+y*W := by dsimp [X,W]; ring
  have left : X l≤x₀-11*W := by rw [xeq]; linarith only [mul_le_mul_of_nonneg_right hl wp.le]
  have right : x₀+11*W≤X h := by rw [xeq]; exact add_le_add_right (mul_le_mul_of_nonneg_right hh wp.le) x₀
  have E := lower φ hφ p epoch s x₀ (X l) (X h) r L hr hr₁ hL past left right cap
  apply S φ hφ p epoch s x₀ q r L l h (max A D) hr hr₁ hL past
    (by linarith only [hl]) (by linarith only [hh]) hq ((zero_le_one.trans d1).trans (le_max_right ..)) anti
  · intro t ht x hx
    exact cap t ht x ⟨by linarith only [hx.1,hr],by linarith only [hx.2,hr]⟩
  · intro z hz w hw
    exact (osc z hz w hw).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg lp.le _))
  · intro z hz
    have low : X (-6)=x₀-6*W := by rw [xeq]; ring
    have high : X 6=x₀+6*W := xeq _
    change z∈Icc (X (-6)) (X 6) at hz
    rw [low,high] at hz
    exact (E z hz).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
end KS.Stability