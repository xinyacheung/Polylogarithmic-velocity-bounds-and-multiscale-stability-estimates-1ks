import KS.Stability.PhysicalSpace.SlopeUniformKernel
import KS.Stability.PhysicalSpace.SlopePhysicalCommutator
open Set MeasureTheory SchwartzMap
open scoped NNReal
namespace KS.Stability

/-- Uniform per-time receiver-test regularity for the genuine conservative
solution on a positive elapsed tail. Constants here are only used against
the commutator that disappears when the kernel radius tends to zero. -/
theorem slope_tail_smooth_bounds (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T d : ℝ≥0) (hd : 0 < d) (f : realL2Space) :
    let z := slopeU φ hφ s T f
    ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ (ρ : Schwartz) (ε : ℝ), ε < δ →
      HasCompactSupport (ρ : ℝ → ℂ) → (∀ r, 0 ≤ (ρ r).re) → (∀ r, (ρ r).im = 0) →
      (∫ r, (ρ r).re) = 1 → (∀ r, ε < |r| → (ρ r).re = 0) → ∀ t : Icc d.val T.val,
      let V := conservative_convolution (z (includeTimeIntervalFrom d T t)) ρ
      (∫ x, (V x)^2) + (∫ x, (deriv V x)^2) ≤ B := by
  intro z
  let u := shiftedKSHeightSlope φ hφ s T
  have hz : z = slopeMap T u f.val z := (((conservative_operator φ hφ s T).choose_spec f).2 z).mpr rfl
  obtain ⟨Z,hZ⟩ := linearizedSlope_mild_exists_H2_tail T d hd u z f.val hz
  let F : C(Icc d.val T.val,L2) := ⟨fun t => h2D1 (Z t),h2D1.continuous.comp Z.continuous⟩
  obtain ⟨A,r,hA,hr,H⟩ := small_kernel_test_bound z
  obtain ⟨B,r',hB,hr',H'⟩ := small_kernel_test_bound F
  refine ⟨A+B,min r r',add_nonneg hA hB,lt_min hr hr',?_⟩
  intro ρ ε hε hc hp hi hm hs t V
  have h₀ (x : ℝ) : V x = (schwartzTestL2 (centeredLinearizedHeightKernel ρ x) (z (includeTimeIntervalFrom d T t))).re :=
    (L2_conservative_test _ ρ x).symm
  have h₁ (x : ℝ) : deriv V x = (schwartzTestL2 (centeredLinearizedHeightKernel ρ x) (F t)).re := by
    change deriv (conservative_convolution (z (includeTimeIntervalFrom d T t)) ρ) x = _
    rw [← hZ t]
    exact slope_deriv_convolution (Z t) ρ hc x
  simp_rw [h₁,h₀]
  exact add_le_add (H ρ ε (lt_min_iff.mp hε).1 hp hi hm hs _) (H' ρ ε (lt_min_iff.mp hε).2 hp hi hm hs t)

end KS.Stability
