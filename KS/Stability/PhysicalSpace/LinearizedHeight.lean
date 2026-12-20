import KS.Stability.PhysicalSpace.LinearizedHeightPhysicalCoefficient
import KS.Stability.PhysicalSpace.LinearizedHeightRegularity

open MeasureTheory SchwartzMap
open scoped NNReal

namespace KS.Stability

/-- On a common short positive window the actual physical drift equation has a
real H¹ primitive and the same slope has a continuous H² lift on every positive tail. -/
theorem exists_physicalKS_linearizedHeight_weak_short_with_H2_tail (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s : ℝ≥0) (hs : 0 < s) :
    ∃ T : ℝ≥0, 0 < T ∧ ∀ (P₀ : H1), star (h1ToL2 P₀) = h1ToL2 P₀ →
      ∃ (P : C(TimeInterval T, H1)), P (initialTime T) = P₀ ∧
        (∀ t, star (h1ToL2 (P t)) = h1ToL2 (P t)) ∧
        (∀ δ : ℝ≥0, 0 < δ → ∃ Z : C(Set.Icc (δ : ℝ) (T : ℝ), H2),
          ∀ t, h2ToL2 (Z t) = h1D1 (P (includeTimeIntervalFrom δ T t))) ∧
        ∀ (ψ : Schwartz) (t : TimeInterval T),
          schwartzTestL2 ψ (h1ToL2 (P t)) - schwartzTestL2 ψ (h1ToL2 P₀) =
          ∫ r' : ℝ in 0..(t : ℝ),
            let r := Set.projIcc 0 (T : ℝ) T.property r'
            schwartzTestL2 (schwartzLinear 0 ψ) (h1ToL2 (P r)) -
              ∫ x : ℝ, ψ x * ((physicalKSHeightSlope φ₀ hφ ((s + timeNNReal r : ℝ≥0) : ℝ) x : ℝ) : ℂ) *
                ((h1D1 (P r)) x) := by
  obtain ⟨T, ht, h⟩ := exists_actualKS_linearizedHeight_weak_short φ₀ hφ s
  refine ⟨T, ht, fun P₀ hP₀ => ?_⟩
  obtain ⟨z, P, _, hz, hinit, hdz, hr, hw⟩ := h P₀ hP₀
  refine ⟨P, hinit, hr, ?_, ?_⟩
  · intro δ hδ
    obtain ⟨Z, hZ⟩ := linearizedSlope_mild_exists_H2_tail T δ hδ _ z _ hz
    exact ⟨Z, fun t => (hZ t).trans (hdz _).symm⟩
  · intro ψ t
    rw [hw]
    apply intervalIntegral.integral_congr
    intro r' _
    let r := Set.projIcc (0 : ℝ) (T : ℝ) T.property r'
    change schwartzTestL2 (schwartzLinear 0 ψ) (h1ToL2 (P r)) -
      schwartzTestL1 ψ (productL1 (shiftedKSHeightSlope φ₀ hφ s T r) (h1D1 (P r)) +
        productL1 (h1D1 (P r)) (shiftedKSHeightSlope φ₀ hφ s T r)) = _
    rw [schwartzTestL1_apply]
    congr 1
    apply integral_congr_ae
    filter_upwards [linearizedHeight_physical_source_ae φ₀ hφ s T r
      (hs.trans_le (le_add_of_nonneg_right (zero_le : 0 ≤ timeNNReal r))) (h1D1 (P r))] with x hx
    rw [hx, mul_assoc]


end KS.Stability

