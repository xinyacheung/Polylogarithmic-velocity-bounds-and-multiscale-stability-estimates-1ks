import KS.Stability.PhysicalSpace.FlankPotentialMaterialBudget
import KS.Stability.Flanks.FlankProfileDerivativeSupport

open Set Filter MeasureTheory SchwartzMap

namespace KS.Stability

/-- On the active part of the actual reference profile, the material
parameter price has one fixed constant. Outside that part the
material parameter error vanishes exactly. This coefficient is
independent of the propagated test and of the choice of cell. -/
theorem physicalTwoFlank_material_uniform_background_rate (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    {r₀ r₁ : ℝ} (h₀ : 0 ≤ r₀) (h₁ : r₀ < r₁) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {t : ℝ} (_ : 0 < t)
      (x M c d : ℝ) (hM : 1 ≤ M) (_ : 0 ≤ d)
      (_ : |physicalKSHeightSlope φ hφ t x| ≤ M)
      (_ : ∀ y, (M^(-1/3+d))⁻¹*(x-y) ∈ Icc (1 : ℝ) 2 →
        |physicalKSHeightSlope φ hφ t y| ≤ M)
      (_ : ∀ y, (-(M^(-1/3+d)))⁻¹*(x-y) ∈ Icc (1 : ℝ) 2 →
        |physicalKSHeightSlope φ hφ t y| ≤ M),
      let r := M^(-1/3+d)
      let hr : 0 < r := Real.rpow_pos_of_pos (zero_lt_one.trans_le hM) _
      let K := M^(1-c)
      let U := physicalKSHeightSlope φ hφ
      let m := physicalTwoFlankCenter φ hφ r hr
      let a := physicalTwoFlankAmplitude φ hφ r hr K
      let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁
      let v := (U t x-m t x)/a t x
      let fp := deriv (flankReferenceProfile r₀ r₁) v
      let V := iteratedDeriv 4 (w t) x+iteratedDeriv 2 (w t) x-
        deriv (w t*U t) x-deriv (fun τ => w τ x) t
      let V₀ := iteratedDeriv 4 (w t) x+iteratedDeriv 2 (w t) x-w t x*deriv (U t) x+
        fp*(iteratedDeriv 4 (U t) x+iteratedDeriv 2 (U t) x)/a t x
      |V-V₀| ≤ B*M^(4/3+c-d) := by
  obtain ⟨A,hA,hAf⟩ := flankReferenceProfile_positive_derivatives_bounded h₀ h₁ 1 (by norm_num)
  obtain ⟨C,hC,hCf⟩ := flankAmplitudeFloor_positive_derivatives_bounded 1 (by norm_num)
  let D := fun j => ∫ y, |(schwartzDerivative j unitFlankKernel y).re|
  have hD (j : ℕ) : 0 ≤ D j := integral_nonneg (fun _ => abs_nonneg _)
  have hD' : 0 ≤ D 4+D 2+3*D 1/2 := by positivity
  have hr₁ : 0 ≤ r₁ := h₀.trans h₁.le
  let B := A*(1+r₁*C)*(D 4+D 2+3*D 1/2)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨B,hB,?_⟩
  intro t ht x M c d hM hd hCen hL hR
  dsimp only
  let r := M^(-1/3+d)
  let K := M^(1-c)
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hr : 0 < r := Real.rpow_pos_of_pos hM0 _
  let U := physicalKSHeightSlope φ hφ
  let m := physicalTwoFlankCenter φ hφ r hr
  let a := physicalTwoFlankAmplitude φ hφ r hr K
  let v := (U t x-m t x)/a t x
  let b := physicalTwoFlankHalfJump φ hφ r hr t x/K
  let fp := deriv (flankReferenceProfile r₀ r₁) v
  have H := physicalTwoFlankWeight_potential_material_error φ hφ ht x M c d r₀ r₁ hM hd hCen hL hR
  apply H.trans
  change |fp| * ((1+|v| * |deriv flankAmplitudeFloor b|)*(D 4+D 2+3*D 1/2)*M^(4/3+c-d)) ≤ _
  rcases le_or_gt |v| r₁ with hv|hv
  · have hs : |v| * |deriv flankAmplitudeFloor b| ≤ r₁*C :=
      mul_le_mul hv (by simpa only [iteratedDeriv_one] using hCf b) (abs_nonneg _) hr₁
    have hf : |fp| ≤ A := by simpa only [fp,iteratedDeriv_one] using hAf v
    have hP : (1+|v| * |deriv flankAmplitudeFloor b|)*(D 4+D 2+3*D 1/2)*M^(4/3+c-d) ≤
        (1+r₁*C)*(D 4+D 2+3*D 1/2)*M^(4/3+c-d) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (add_le_add (le_refl (1 : ℝ)) hs) hD') (Real.rpow_nonneg hM0.le _)
    exact (mul_le_mul hf hP (by positivity) hA).trans_eq (by dsimp only [B]; ring)
  · have H0 : fp = 0 := by
      simpa only [fp,iteratedDeriv_one] using
        flankReferenceProfile_derivative_zero_tail h₀ h₁ hv (n := 1) (by norm_num)
    rw [H0,abs_zero,zero_mul]
    exact mul_nonneg hB (Real.rpow_nonneg hM0.le _)


end KS.Stability
