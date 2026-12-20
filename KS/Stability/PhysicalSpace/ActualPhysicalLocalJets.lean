import KS.Stability.PhysicalSpace.ActualFourLocalJets
import KS.Stability.Estimates.NormalizedPhysicalJetScaling

open Set
open scoped ContDiff

namespace KS.Stability

/-- Return the protected local estimate to the actual physical height
slope in the original coordinates. The velocity cap is relative to
the same physical Galilean speed throughout the true past. -/
theorem physicalKS_four_local_jets_galilean_past :
    ∃ B ≥ 1, ∀ (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (p s x₀ r : ℝ),
      0 < r → r^2 ≤ 1 → 0 < s-4*r^4 →
      (∀ u ∈ Icc (-4 : ℝ) 0, ∀ z ∈ Icc (-8 : ℝ) 8,
        r^3*|physicalKSHeightSlope φ hφ (s+r^4*u) (x₀+r*z+p*(r^4*u))-p| ≤ 1) →
      ∀ j ∈ Icc (1 : ℕ) 4,
        |iteratedDeriv j (physicalKSHeightSlope φ hφ s) x₀| ≤ B/r^(j+3) := by
  obtain ⟨B,hB,HB⟩ := physicalKS_four_normalized_jets_of_actual_local_past
  refine ⟨B,hB,?_⟩
  intro φ hφ p s x₀ r hr hr₂ htime hAmp j hj
  have hp : 0 < s+r^4*(-4) := by linarith
  have hs : 0 < s := htime.trans_le (sub_le_self _ (by positivity))
  let V := physicalKSNormalizedVelocity φ hφ p s x₀ r
  have hV (u : ℝ) (hu : u ∈ Icc (-4 : ℝ) 0) (z : ℝ) (hz : z ∈ Icc (-8 : ℝ) 8) :
      |V u z| ≤ 1 := by
    have H := hAmp u hu z hz
    unfold V physicalKSNormalizedVelocity physicalKSGalileanVelocity
    rw [abs_mul,abs_of_pos (by positivity : 0 < r^3),
      show s+r^4*u-s = r^4*u by ring]
    exact H
  have H := HB φ hφ p s x₀ r (-4) 0 8 hr hr₂ hp hV 0 (by norm_num) 0 (by norm_num) j hj.2
  have e := physicalKS_normalized_positive_jet_scaling φ hφ (p := p) (x₀ := x₀)
    (r := r) (τ := 0) (by simpa only [mul_zero,add_zero] using hs) j
      (zero_lt_one.trans_le hj.1) hj.2 0
  have e' : iteratedDeriv j (V 0) 0 = r^(j+3)*iteratedDeriv j (physicalKSHeightSlope φ hφ s) x₀ := by
    simpa only [mul_zero,add_zero,sub_self] using e
  rw [e',abs_mul,abs_of_pos (by positivity : 0 < r^(j+3))] at H
  exact (le_div_iff₀ (by positivity : 0 < r^(j+3))).2 (by simpa only [mul_comm] using H)

/-- Amplitude form of the same protected estimate, with the exact
physical natural age and side buffer. -/
theorem physicalKS_four_local_jets_of_amplitude_protected_past :
    ∃ B ≥ 1, ∀ (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (p s x₀ V : ℝ),
      1 ≤ V →
      let r := V^(-1/3 : ℝ)
      0 < s-4*r^4 →
      (∀ u ∈ Icc (-4 : ℝ) 0, ∀ z ∈ Icc (-8 : ℝ) 8,
        |physicalKSHeightSlope φ hφ (s+r^4*u) (x₀+r*z+p*(r^4*u))-p| ≤ V) →
      ∀ j ∈ Icc (1 : ℕ) 4,
        |iteratedDeriv j (physicalKSHeightSlope φ hφ s) x₀| ≤ B*V^(1+(j : ℝ)/3) := by
  obtain ⟨B,hB,HB⟩ := physicalKS_four_local_jets_galilean_past
  refine ⟨B,hB,?_⟩
  intro φ hφ p s x₀ V hV
  dsimp only
  intro hTime hAmp j hj
  let r := V^(-1/3 : ℝ)
  have hVp : 0 < V := zero_lt_one.trans_le hV
  have hr : 0 < r := Real.rpow_pos_of_pos hVp _
  have hr₁ : r ≤ 1 := by
    calc
      V^(-1/3 : ℝ) ≤ V^(0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hV (by norm_num)
      _ = 1 := Real.rpow_zero V
  have hr₂ : r^2 ≤ 1 := by nlinarith only [mul_le_mul hr₁ hr₁ hr.le zero_le_one]
  have hc : r^3 = V⁻¹ := by
    dsimp [r]
    rw [← Real.rpow_natCast,← Real.rpow_mul hVp.le,show (-1/3 : ℝ)*((3 : ℕ) : ℝ) = -1 by norm_num,
      Real.rpow_neg hVp.le,Real.rpow_one]
  have hA (u : ℝ) (hu : u ∈ Icc (-4 : ℝ) 0) (z : ℝ) (hz : z ∈ Icc (-8 : ℝ) 8) :
      r^3*|physicalKSHeightSlope φ hφ (s+r^4*u) (x₀+r*z+p*(r^4*u))-p| ≤ 1 := by
    rw [hc]
    exact (mul_le_mul_of_nonneg_left (hAmp u hu z hz) (inv_nonneg.mpr hVp.le)).trans_eq
      (inv_mul_cancel₀ hVp.ne')
  have H := HB φ hφ p s x₀ r hr hr₂ hTime hA j hj
  have hScale : (r^(j+3))⁻¹ = V^(1+(j : ℝ)/3) := by
    dsimp [r]
    rw [← Real.rpow_natCast,← Real.rpow_mul hVp.le,← Real.rpow_neg hVp.le]
    congr 1
    push_cast
    ring
  simpa only [div_eq_mul_inv,hScale] using H


end KS.Stability
