import KS.Stability.FiniteIntervals.HLPhysicalTerminalSlice
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability
/-- First genuine local energy slice obtained directly from the old
finite birth and its true terminal height comparison. No quartic translation
estimate or future interval is assumed. -/
theorem finite_HL_physical_first_slice :
    ∃ C J : ℝ, 1≤C ∧ 1≤J ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (p s x₀ q r L l h A : ℝ), 0<r → r^2≤1 → 1≤L → 0<s-4*r^4 →
      l≤ -10 → 10≤h → |q|≤(r^3)⁻¹ → 0≤A → r^2*L≤L^(-(6/25:ℝ)) →
      let T := r^4*L
      let W := r*L
      let X := fun y => x₀+r*(L*y)
      let H := physicalKSGalileanHeight φ hφ p s
      (∀ t∈Icc (s-4*r^4) (s+2*T),∀ x∈Icc (X l) (X h),|physicalKSGalileanVelocity φ hφ p s t x|≤(r^3)⁻¹) →
      (∀ z∈Icc (X (-10)) (X 10),∀ w∈Icc (X (-10)) (X 10),
        r^2*|H s z-H s w-q*(z-w)|≤A*L^(19/25:ℝ)) →
      (∀ z∈Icc (X (-6)) (X 6),r^2*(finiteProtectedHLValue (H s) (X l) (X h) (2*T) z-H (s+2*T) z)
        ≤A*(Real.sqrt (2*L*Real.log (2+2*L))+2*(r^2)^2*L)) →
      let B := 16*(6*A+2*(rayKernelCost 3+rayKernelCost 1))
      r^5*(∫ x in x₀-W/2..x₀+W/2,(physicalKSGalileanVelocity φ hφ (p+q) s (s+2*T) x)^2)≤
        32*C*(2*B+12*(16*J)^2)*L^(19/25:ℝ) := by
  obtain ⟨C,J,c1,j1,slice⟩ := finite_HL_physical_terminal_slice
  refine ⟨C,J,c1,j1,?_⟩
  intro φ hφ p s x₀ q r L l h A hr hr₁ hL past lo hi hq hA anti T W X H old osc lower B
  have lp := zero_lt_one.trans_le hL
  have wp : 0<W := mul_pos hr lp
  have hs := past.trans_le (sub_le_self s (by positivity))
  have cap (t : ℝ) (ht : t∈Icc s (s+2*T)) (x : ℝ) (hx : x∈Icc (X l) (X h)) :=
    old t ⟨(sub_le_self s (by positivity)).trans ht.1,ht.2⟩ x hx
  have powp : (r^2)^2≤L^(-(6/25:ℝ)) := (show (r^2)^2≤r^2*L by
    nlinarith only [mul_le_mul_of_nonneg_left (hr₁.trans hL) (sq_nonneg r)]).trans anti
  have M := finite_HL_physical_rectangle_mass φ hφ p s x₀ r L l h q A hs hr hL lo hi hq hA hr₁ powp cap osc lower
  have bbox : Icc (x₀-7*W) (x₀+7*W)⊆Icc (X l) (X h) := by
    intro x hx
    have low := mul_le_mul_of_nonneg_left lo wp.le
    have high := mul_le_mul_of_nonneg_left hi wp.le
    dsimp only [W] at wp low high hx; dsimp only [X]; constructor <;> nlinarith only [low,high,hx.1,hx.2,wp]
  apply slice φ hφ p s x₀ q r L B hr hr₁ hL past hq anti
    (fun t ht x hx => old t ht x (bbox hx))
  rw [mul_assoc]
  exact M
end KS.Stability
