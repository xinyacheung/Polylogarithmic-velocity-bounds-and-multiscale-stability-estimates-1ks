import KS.Stability.Estimates.ProtectedActualFootError
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators
namespace KS.Stability
/-- Uniform payment of the interpolated foot source at every actual layer.
The common cap applies to each protected moving past, not only to its tip. -/
theorem protected_layer_foot_payment :
    ∃ C : ℝ,1≤C ∧ ∀ {n : ℕ} (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (t V Θ z : ℝ) (l r pl pr w θ : Fin n → ℝ),
      (∀ j,ProtectedActualFootPast φ hφ (pl j) t (l j) V) →
      (∀ j,ProtectedActualFootPast φ hφ (pr j) t (r j) V) →
      (∀ j,0≤w j ∧ w j≤1) → (∀ j,0≤θ j) → (∑ j,θ j)≤Θ →
      |(∑ j,θ j*((1-w j)*physicalKSHeightLinearTerm φ hφ t (l j)+
          w j*physicalKSHeightLinearTerm φ hφ t (r j)))*z^2/2|≤(Θ*C*V^2/2)*z^2 := by
  obtain ⟨C,hC,H⟩ := physicalKS_protected_foot_linear_error
  refine ⟨C,hC,?_⟩
  intro n φ hφ t V Θ z l r pl pr w θ hl hr hw hθ hsum
  let e (j : Fin n) := (1-w j)*physicalKSHeightLinearTerm φ hφ t (l j)+w j*physicalKSHeightLinearTerm φ hφ t (r j)
  have he (j : Fin n) : |e j|≤C*V^2 := H φ hφ t (l j) (r j) (pl j) (pr j) V (w j) (hl j) (hr j) (hw j).1 (hw j).2
  have hb : |∑ j,θ j*e j|≤Θ*(C*V^2) := calc
    _ ≤ ∑ j,|θ j*e j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j,θ j*(C*V^2) := Finset.sum_le_sum (fun j _ => by rw [abs_mul,abs_of_nonneg (hθ j)]; exact mul_le_mul_of_nonneg_left (he j) (hθ j))
    _ = (∑ j,θ j)*(C*V^2) := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum (by positivity)
  change |(∑ j,θ j*e j)*z^2/2|≤_
  rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg z),abs_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg z)]
end KS.Stability