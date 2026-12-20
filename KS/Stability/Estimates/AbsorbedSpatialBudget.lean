import KS.Stability.PhysicalSpace.ActualSpatialBudget
import KS.Stability.FiniteIntervals.LayerWeight

open Set Filter MeasureTheory
open scoped NNReal ENNReal BigOperators

namespace KS.Stability

/-- Absorb the quartic slope in the signed material cost, keeping one eighth
of the squared gap slopes, and bound curvature by the actual layer radii. -/
theorem absorbed_spatial_budget {k : ℕ} (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (h θ V : Fin k → ℝ)
    (hh : ∀ j, 0 < h j) (hθ : ∀ j, 0 ≤ θ j) (hV : ∀ j, 0 ≤ V j)
    {t : ℝ} (ht : 0 < t) (P : H1) (Z : H2) (hZ : h2ToL2 Z = h1D1 P) (C Q : ℝ)
    (hq : ∀ x, |deriv (physicalKSHeightSlope φ hφ t) x| ≤ Q)
    (hd : ∀ j x, |deriv (physicalKSHeightGap φ hφ (h j) t) x| ≤ C*V j)
    (hbudget : 513*C^2*(∑ j, θ j*V j^(2/3 : ℝ))^3 ≤ 2) :
    let B := fun x => ∑ j, physicalKSHeightWeight φ hφ (h j) (θ j) t x
    let A := deriv B
    let W := fun x => (h1Representative P x).re
    let Y := fun x => Real.exp (-B x)*W x
    let S := fun x => ∑ j, θ j*(deriv (physicalKSHeightGap φ hφ (h j) t) x)^2
    let z := (∑ j, θ j)*Q
    (∫ x, linearizedHeightWeakJetDensity (B x) (A x) (deriv A x) 0 (W x)
      (h2Representative0 Z x).re (h2Representative1 Z x).re) -
      ((∑ j, θ j)/2)*(∫ x, physicalKSHeightLinearTerm φ hφ t x*(Y x)^2) -
      (∫ x, S x*(Y x)^2)/4 ≤
      -(1/4 : ℝ)*(∫ x, (deriv (deriv Y) x)^2) - (∫ x, S x*(Y x)^2)/8 +
      (4+(1+65*z^2)/4+17*(z^2+(∑ j, θ j/h j)^2))*(∫ x, (Y x)^2) := by
  let B := fun x => ∑ j, physicalKSHeightWeight φ hφ (h j) (θ j) t x
  let A := deriv B
  let W := fun x => (h1Representative P x).re
  let Y := fun x => Real.exp (-B x)*W x
  let d := fun j => deriv (physicalKSHeightGap φ hφ (h j) t)
  let S := fun x => ∑ j, θ j*(d j x)^2
  let z := (∑ j, θ j)*Q
  let M := (z^2+(∑ j, θ j/h j)^2)/2
  have hz : ∀ᵐ x ∂volume, |(∑ j, θ j)*deriv (physicalKSHeightSlope φ hφ t) x| ≤ z := by
    apply Eventually.of_forall
    intro x
    rw [abs_mul,abs_of_nonneg (Finset.sum_nonneg fun j _ => hθ j)]
    exact mul_le_mul_of_nonneg_left (hq x) (Finset.sum_nonneg fun j _ => hθ j)
  have H := actual_spatial_budget φ hφ h θ hh ht P Z hZ z hz
  obtain ⟨_,_,_,_,hy,_,_,hA₂,hDA,_,_⟩ := conjugated_actual_regularity φ hφ h θ hh ht P Z hZ
  have hs {f : ℝ → ℝ} (hf : MemLp f 2 volume) : Integrable (fun x => (f x)^2) volume :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have hSm : Measurable S := Finset.measurable_fun_sum _ fun j _ =>
    measurable_const.mul ((measurable_deriv _).pow_const 2)
  have hSb : MemLp S ∞ volume := by
    apply memLp_top_of_bound hSm.aestronglyMeasurable (∑ j, θ j*(C*V j)^2)
    apply Eventually.of_forall
    intro x
    have hn : 0 ≤ S x := Finset.sum_nonneg fun j _ => mul_nonneg (hθ j) (sq_nonneg _)
    rw [Real.norm_of_nonneg hn]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hd j x) 2) (hθ j)
  have hS : Integrable (fun x => S x*(Y x)^2) volume :=
    memLp_one_iff_integrable.mp (hSb.fun_mul (memLp_one_iff_integrable.mpr (hs hy)))
  have h4 : 513*(∫ x, (A x^2*Y x)^2) ≤ (1/8 : ℝ)*(∫ x, S x*(Y x)^2) := by
    rw [← integral_const_mul,← integral_const_mul]
    apply integral_mono ((hs hA₂).const_mul _) (hS.const_mul _)
    intro x
    have hax := physical_layer_quartic φ hφ h θ V hh hθ hV ht x C 0 (fun j => hd j x) hbudget
    change -(S x/4)-0+513*(A x)^4 ≤ -(S x/8)-0 at hax
    nlinarith only [mul_le_mul_of_nonneg_right hax (sq_nonneg (Y x))]
  have hJ : (∫ x, (deriv A x*Y x)^2) ≤ M*(∫ x, (Y x)^2) := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hs hDA) ((hs hy).const_mul _)
    filter_upwards [layer_curvature_budget φ hφ h θ hh hθ ht Q hq] with x hx
    change (deriv A x)^2 ≤ M at hx
    change (deriv A x*Y x)^2 ≤ M*(Y x)^2
    simpa only [mul_pow] using mul_le_mul_of_nonneg_right hx (sq_nonneg (Y x))
  dsimp only at H ⊢
  dsimp only [M] at hJ
  linarith only [H,h4,hJ]

end KS.Stability
