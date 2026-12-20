import KS.Stability.PhysicalSpace.FlankSpatialPotentialJets
import KS.Stability.Estimates.ReferenceSpatialPolynomialBudget

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

/-- At the actual physical observation point, the frozen spatial
reference block differs only by the measured jet errors, with the
correct k² and k⁴ scaling in the two slots. -/
theorem physicalTwoFlankWeight_frozenSpatial_error (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (r : ℝ) (hr : 0 < r)
    {K : ℝ} (hK : 0 < K) (r₀ r₁ : ℝ) {t : ℝ} (ht : 0 < t)
    (x k A B ε : ℝ) (hk : 0 < k) (hA : 0 ≤ A) (hB : 1 ≤ B) (hε : 0 ≤ ε) :
    let U := physicalKSHeightSlope φ hφ t
    let m := physicalTwoFlankCenter φ hφ r hr t
    let a := physicalTwoFlankAmplitude φ hφ r hr K t
    let v := fun y => (U y-m y)/a y
    let f := fun j => iteratedDeriv j (flankReferenceProfile r₀ r₁) (v x)
    let V := fun j => iteratedDeriv j v x
    let J := fun j => iteratedDeriv j U x/a x
    let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t
    let B₂ := f 1*J 2+f 2*(J 1)^2
    let B₄ := f 1*J 4+4*f 2*J 1*J 3+3*f 2*(J 2)^2+
      6*f 3*(J 1)^2*J 2+f 4*(J 1)^4
    (∀ j, 1 ≤ j → j ≤ 4 → |f j| ≤ A) →
    (∀ j, 1 ≤ j → j ≤ 4 → |V j| ≤ B*k^j ∧ |J j| ≤ B*k^j ∧ |V j-J j| ≤ ε*k^j) →
    |iteratedDeriv 2 w x-B₂| ≤ 3*A*B*ε*k^2 ∧
      |iteratedDeriv 4 w x-B₄| ≤ 37*A*B^3*ε*k^4 := by
  dsimp only
  intro hf hh
  let U := physicalKSHeightSlope φ hφ t
  let m := physicalTwoFlankCenter φ hφ r hr t
  let a := physicalTwoFlankAmplitude φ hφ r hr K t
  let v := fun y => (U y-m y)/a y
  let f := fun j => iteratedDeriv j (flankReferenceProfile r₀ r₁) (v x)
  let V := fun j => iteratedDeriv j v x
  let J := fun j => iteratedDeriv j U x/a x
  let fs := fun j => if 1 ≤ j ∧ j ≤ 4 then f j else 0
  let Vs := fun j => if 1 ≤ j ∧ j ≤ 4 then V j/k^j else 0
  let Js := fun j => if 1 ≤ j ∧ j ≤ 4 then J j/k^j else 0
  have B0 : 0 ≤ B := zero_le_one.trans hB
  have hfs (j : ℕ) : |fs j| ≤ A := by
    by_cases h : 1 ≤ j ∧ j ≤ 4
    · simpa only [fs,ite_eq_left h] using hf j h.1 h.2
    · simp [fs,h,hA]
  have hv (j : ℕ) : |Vs j| ≤ B := by
    by_cases h : 1 ≤ j ∧ j ≤ 4
    · simp only [Vs,ite_eq_left h,abs_div,abs_of_pos (pow_pos hk j)]
      exact (div_le_iff₀ (pow_pos hk _)).mpr (hh j h.1 h.2).1
    · simp [Vs,h,B0]
  have hj (j : ℕ) : |Js j| ≤ B := by
    by_cases h : 1 ≤ j ∧ j ≤ 4
    · simp only [Js,ite_eq_left h,abs_div,abs_of_pos (pow_pos hk j)]
      exact (div_le_iff₀ (pow_pos hk _)).mpr (hh j h.1 h.2).2.1
    · simp [Js,h,B0]
  have he (j : ℕ) : |Vs j-Js j| ≤ ε := by
    by_cases h : 1 ≤ j ∧ j ≤ 4
    · simp only [Vs,Js,ite_eq_left h,← sub_div,abs_div,abs_of_pos (pow_pos hk j)]
      exact (div_le_iff₀ (pow_pos hk _)).mpr (hh j h.1 h.2).2.2
    · simp [Vs,Js,h,hε]
  obtain ⟨H₂,H₄⟩ := reference_spatial_polynomial_error fs Vs Js A B ε hA hB hε hfs hv hj he
  obtain ⟨e₂,e₄⟩ := physicalTwoFlankWeight_spatial_composition_jets φ hφ r hr hK r₀ r₁ ht x
  have hn₂ := mul_le_mul_of_nonneg_right H₂ (pow_nonneg hk.le 2)
  have hn₄ := mul_le_mul_of_nonneg_right H₄ (pow_nonneg hk.le 4)
  norm_num [fs,Vs,Js] at hn₂ hn₄
  have E₂ : (f 1*(V 2/k^2)+f 2*(V 1/k)^2-
      (f 1*(J 2/k^2)+f 2*(J 1/k)^2))*k^2 =
      f 1*V 2+f 2*(V 1)^2-(f 1*J 2+f 2*(J 1)^2) := by
    field_simp [hk.ne']
  have E₄ : (f 1*(V 4/k^4)+4*f 2*(V 1/k)*(V 3/k^3)+3*f 2*(V 2/k^2)^2+
      6*f 3*(V 1/k)^2*(V 2/k^2)+f 4*(V 1/k)^4-
      (f 1*(J 4/k^4)+4*f 2*(J 1/k)*(J 3/k^3)+3*f 2*(J 2/k^2)^2+
        6*f 3*(J 1/k)^2*(J 2/k^2)+f 4*(J 1/k)^4))*k^4 =
      f 1*V 4+4*f 2*V 1*V 3+3*f 2*(V 2)^2+6*f 3*(V 1)^2*V 2+f 4*(V 1)^4-
      (f 1*J 4+4*f 2*J 1*J 3+3*f 2*(J 2)^2+6*f 3*(J 1)^2*J 2+f 4*(J 1)^4) := by
    field_simp [hk.ne']
  have hAbs (z : ℝ) (n : ℕ) : |z| *k^n = |z*k^n| := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg hk.le n)]
  rw [hAbs _ 2,E₂] at hn₂
  rw [hAbs _ 4,E₄] at hn₄
  constructor
  · rw [e₂]
    exact hn₂
  · rw [e₄]
    exact hn₄


end KS.Stability