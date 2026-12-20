import KS.Stability.PhysicalSpace.ActualPhysicalLocalJets
import KS.Stability.Estimates.GalileanHeightRectangleBounds

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators

namespace KS.Stability

/-- Eligibility for a foot residual bound refers to the original
solution on its own physical past, relative to a single actual speed. -/
def ProtectedActualFootPast (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (p t x V : ℝ) : Prop :=
  1 ≤ V ∧
  let r := V^(-1/3 : ℝ)
  0 < t-4*r^4 ∧
    ∀ a ∈ Icc (-4 : ℝ) 0, ∀ b ∈ Icc (-8 : ℝ) 8,
      |physicalKSHeightSlope φ hφ (t+r^4*a) (x+r*b+p*(r^4*a))-p| ≤ V

/-- A common physical foot amplitude cap gives the actual interpolated
linear error, with no dependence on the amplitude of an outer layer.
The theorem charges the displayed amplitude; a radius-only bound
requires separate radius-only eligibility at each foot. -/
theorem physicalKS_protected_foot_linear_error :
    ∃ C ≥ 1, ∀ (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
      (t l r pₗ pᵣ V w : ℝ),
      ProtectedActualFootPast φ hφ pₗ t l V →
      ProtectedActualFootPast φ hφ pᵣ t r V →
      0 ≤ w → w ≤ 1 →
      |(1-w)*physicalKSHeightLinearTerm φ hφ t l+w*physicalKSHeightLinearTerm φ hφ t r| ≤ C*V^2 := by
  obtain ⟨B,hB,HB⟩ := physicalKS_four_local_jets_of_amplitude_protected_past
  refine ⟨2*B,by linarith only [hB],?_⟩
  intro φ hφ t l r pₗ pᵣ V w hl hr hw₀ hw₁
  have hFoot (p x : ℝ) (hp : ProtectedActualFootPast φ hφ p t x V) :
      |physicalKSHeightLinearTerm φ hφ t x| ≤ (2*B)*V^2 := by
    obtain ⟨hV,hPast,hAmp⟩ := hp
    have H := HB φ hφ p t x V hV hPast hAmp
    have h₁ := H 1 (by norm_num)
    have h₃ := H 3 (by norm_num)
    rw [iteratedDeriv_one] at h₁
    have ht : 0 < t := hPast.trans_le (sub_le_self _ (by positivity))
    have HB₁ : B*V^(1+((1 : ℕ) : ℝ)/3) ≤ B*V^2 := by
      rw [← Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hV (by norm_num)) (by linarith only [hB])
    have HB₃ : B*V^(1+((3 : ℕ) : ℝ)/3) = B*V^2 := by
      rw [show (1+((3 : ℕ) : ℝ)/3) = (2 : ℝ) by norm_num,Real.rpow_two]
    have h₁' := h₁.trans HB₁
    have h₃' := h₃.trans_eq HB₃
    rw [physicalKS_height_linear_term_velocity φ hφ ht]
    have H' := abs_sub (-(deriv (physicalKSHeightSlope φ hφ t) x))
      (iteratedDeriv 3 (physicalKSHeightSlope φ hφ t) x)
    rw [abs_neg] at H'
    exact H'.trans (by linarith only [h₁',h₃'])
  have H := abs_add_le ((1-w)*physicalKSHeightLinearTerm φ hφ t l)
    (w*physicalKSHeightLinearTerm φ hφ t r)
  apply H.trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hw₁),abs_of_nonneg hw₀]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hFoot pₗ l hl) (sub_nonneg.mpr hw₁))
    (mul_le_mul_of_nonneg_left (hFoot pᵣ r hr) hw₀)).trans_eq (by ring)


end KS.Stability
