import KS.Stability.Flanks.FlankReferenceProfile
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Group.Bounded

open Set Filter
open scoped NNReal ContDiff Topology

namespace KS.Stability

/-- The transition of the analytic amplitude floor does not add
a scale-dependent derivative constant. -/
theorem flankAmplitudeFloor_positive_derivatives_bounded (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x, |iteratedDeriv n flankAmplitudeFloor x| ≤ C := by
  let G := iteratedDeriv n flankAmplitudeFloor
  have hc : Continuous G := flankAmplitudeFloor_contDiff.continuous_iteratedDeriv n (by simp)
  have hk : IsCompact (Icc (0 : ℝ) 3) := isCompact_Icc
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 1,le_max_right _ _,fun x => ?_⟩
  rcases le_or_gt 0 x with hx|hx
  · rcases le_or_gt x 3 with hx'|hx'
    · simpa only [Real.norm_eq_abs] using (hC x ⟨hx,hx'⟩).trans (le_max_left C 1)
    · have hEq : flankAmplitudeFloor =ᶠ[𝓝 x] fun y => y := by
        filter_upwards [Ioi_mem_nhds (show 2 < x by linarith)] with y hy
        exact flankAmplitudeFloor_on_large hy.le
      rw [hEq.iteratedDeriv_eq n]
      change |iteratedDeriv n id x| ≤ _
      rw [iteratedDeriv_id]
      have hN : n ≠ 0 := hn.ne'
      rcases eq_or_ne n 1 with rfl|h1
      · simp
      · simp [hN,h1,zero_le_one.trans (le_max_right C (1 : ℝ))]
  · have hEq : flankAmplitudeFloor =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [Iio_mem_nhds (show x < 1 by linarith)] with y hy
      exact flankAmplitudeFloor_on_core hy.le
    rw [hEq.iteratedDeriv_eq n,iteratedDeriv_const]
    simp [hn.ne',zero_le_one.trans (le_max_right C (1 : ℝ))]

/-- Every positive derivative of the positive reference profile is
supported on its declared active argument range. -/
theorem flankReferenceProfile_derivative_zero_tail {r₀ r₁ x : ℝ}
    (h₀ : 0 ≤ r₀) (h₁ : r₀ < r₁) (hx : r₁ < |x|) {n : ℕ} (hn : 0 < n) :
    iteratedDeriv n (flankReferenceProfile r₀ r₁) x = 0 := by
  have hEq : flankReferenceProfile r₀ r₁ =ᶠ[𝓝 x] fun _ => 17/20 := by
    filter_upwards [continuous_abs.continuousAt.tendsto.eventually (Ioi_mem_nhds hx)] with y hy
    exact flankReferenceProfile_on_tail h₀ h₁ hy.le
  rw [hEq.iteratedDeriv_eq n,iteratedDeriv_const]
  simp [hn.ne']

theorem flankReferenceProfile_positive_derivatives_bounded {r₀ r₁ : ℝ}
    (h₀ : 0 ≤ r₀) (h₁ : r₀ < r₁) (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |iteratedDeriv n (flankReferenceProfile r₀ r₁) x| ≤ C := by
  have hc := (flankReferenceProfile_contDiff r₀ r₁).continuous_iteratedDeriv n (by simp)
  have hk : IsCompact (Icc (-r₁) r₁) := isCompact_Icc
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B 0,le_max_right _ _,fun x => ?_⟩
  rcases le_or_gt |x| r₁ with hx|hx
  · simpa only [Real.norm_eq_abs] using (hB x (abs_le.mp hx)).trans (le_max_left B 0)
  · rw [flankReferenceProfile_derivative_zero_tail h₀ h₁ hx hn,abs_zero]
    exact le_max_right _ _


end KS.Stability
