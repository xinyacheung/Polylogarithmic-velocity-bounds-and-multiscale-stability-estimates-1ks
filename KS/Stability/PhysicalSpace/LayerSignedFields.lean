import KS.Stability.PhysicalSpace.LayerWeakJetCoefficients
import KS.Stability.PhysicalSpace.ActualFootCosts

open Set Filter MeasureTheory
open scoped ENNReal BigOperators

namespace KS.Stability

/-- Measurable joint representatives of the pressure, the chord geometry,
and the weighted squared gap slope on a fixed true physical slab. -/
noncomputable def physicalLayerSignedFields {k : ℕ} (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (h θ : Fin k → ℝ) {a c : ℝ} (hac : a ≤ c) :=
  (fun p : ℝ × ℝ => 2*(physicalWeakJetCoefficients φ hφ 1 0 hac).2.2.2 p,
    fun p : ℝ × ℝ => ∑ j, θ j*physicalKSFootGeometry φ hφ (h j) hac p,
    fun p : ℝ × ℝ => ∑ j, θ j*(deriv (fun x => clampedPhysicalKSHeightGap φ hφ (h j) hac x p.1) p.2)^2)

set_option maxHeartbeats 1400000 in
theorem physicalLayerSignedFields_measurable {k : ℕ} (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (h θ : Fin k → ℝ) (hh : ∀ j, 0 < h j)
    {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) :
    let F := physicalLayerSignedFields φ hφ h θ hac
    Measurable F.1 ∧ Measurable F.2.1 ∧ Measurable F.2.2 := by
  dsimp only [physicalLayerSignedFields]
  refine ⟨measurable_const.mul (physicalWeakJetCoefficients_measurable φ hφ
    (θ := 0) (show (0 : ℝ) < 1 by norm_num) ha hac).2.2.2, ?_, ?_⟩
  · exact Finset.measurable_fun_sum _ fun j _ => measurable_const.mul
      (physicalKSFootGeometry_measurable φ hφ (hh j) ha hac)
  · apply Finset.measurable_fun_sum
    intro j _
    let f := fun t x => clampedPhysicalKSHeightGap φ hφ (h j) hac x t
    have hc : Continuous (Function.uncurry f) := by
      change Continuous (Function.uncurry (clampedPhysicalKSHeightGap φ hφ (h j) hac) ∘ Prod.swap)
      exact (clampedPhysicalKSHeightGap_continuous φ hφ (hh j) ha hac).comp continuous_swap
    have hm := measurable_deriv_with_param (f := f) hc
    exact measurable_const.mul (hm.pow_const 2)

theorem physicalLayerSignedFields_on_window {k : ℕ} (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (h θ : Fin k → ℝ)
    {a c t : ℝ} (hac : a ≤ c) (ht : t ∈ Icc a c) (x : ℝ) :
    let F := physicalLayerSignedFields φ hφ h θ hac
    F.1 (t,x) = deriv (physicalKSHeightSlope φ hφ t) x ∧
    F.2.1 (t,x) = ∑ j, θ j*physicalKSFootGeometry φ hφ (h j) hac (t,x) ∧
    F.2.2 (t,x) = ∑ j, θ j*(deriv (physicalKSHeightGap φ hφ (h j) t) x)^2 := by
  dsimp only [physicalLayerSignedFields]
  refine ⟨?_,rfl,?_⟩
  · rw [(physicalWeakJetCoefficients_on_window φ hφ 1 0 hac ht x).2.2]
    simp only [zero_div,zero_mul,sub_zero]
    ring
  · simp only [clampedPhysicalKSHeightGap,projIcc_of_mem hac ht]

set_option maxHeartbeats 1400000 in
theorem physicalLayerSignedFields_memLp {k : ℕ} (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (h θ V : Fin k → ℝ)
    (hh : ∀ j, 0 < h j) (hθ : ∀ j, 0 ≤ θ j)
    {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) (Q C : ℝ)
    (hq : ∀ t ∈ Icc a c, ∀ x, |deriv (physicalKSHeightSlope φ hφ t) x| ≤ Q)
    (hd : ∀ t ∈ Icc a c, ∀ j x, |deriv (physicalKSHeightGap φ hφ (h j) t) x| ≤ C*V j) :
    let F := physicalLayerSignedFields φ hφ h θ hac
    let μ := ((volume : Measure ℝ).restrict (Ioc a c)).prod (volume : Measure ℝ)
    MemLp F.1 ∞ μ ∧ MemLp F.2.1 ∞ μ ∧ MemLp F.2.2 ∞ μ := by
  dsimp only
  let F := physicalLayerSignedFields φ hφ h θ hac
  let μ := ((volume : Measure ℝ).restrict (Ioc a c)).prod (volume : Measure ℝ)
  obtain ⟨hmq,hmG,hmD⟩ := physicalLayerSignedFields_measurable φ hφ h θ hh ha hac
  obtain ⟨L,hL,hLip⟩ := physicalKSHeight_space_lipschitz_on φ hφ ha hac
  have htμ : ∀ᵐ p ∂μ, p.1 ∈ Icc a c := by
    apply (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Icc)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Eventually.of_forall fun _ => ⟨ht.1.le,ht.2⟩
  refine ⟨memLp_top_of_bound hmq.aestronglyMeasurable Q ?_,
    memLp_top_of_bound hmG.aestronglyMeasurable (∑ j, θ j*(2*L^2)) ?_,
    memLp_top_of_bound hmD.aestronglyMeasurable (∑ j, θ j*(C*V j)^2) ?_⟩
  · filter_upwards [htμ] with p hp
    change ‖F.1 p‖ ≤ Q
    have H := (physicalLayerSignedFields_on_window φ hφ h θ hac hp p.2).1
    rw [Real.norm_eq_abs]
    exact H ▸ hq p.1 hp p.2
  · filter_upwards [htμ] with p hp
    change ‖F.2.1 p‖ ≤ _
    have H := (physicalLayerSignedFields_on_window φ hφ h θ hac hp p.2).2.1
    change F.2.1 p = _ at H
    rw [H]
    have hg (j : Fin k) := actual_foot_costs φ hφ (hh j) ha hac hp hL (hLip p.1 hp) p.2
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hθ j) (hg j).2.2.2.1)]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hg j).2.2.2.2.1 (hθ j)
  · filter_upwards [htμ] with p hp
    change ‖F.2.2 p‖ ≤ _
    have H := (physicalLayerSignedFields_on_window φ hφ h θ hac hp p.2).2.2
    change F.2.2 p = _ at H
    rw [H]
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hθ j) (sq_nonneg _))]
    apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (hθ j)
    rw [← sq_abs (deriv (physicalKSHeightGap φ hφ (h j) p.1) p.2)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hd p.1 hp j p.2) 2


end KS.Stability