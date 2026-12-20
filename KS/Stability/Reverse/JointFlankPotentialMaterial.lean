import KS.Stability.PhysicalSpace.FlankPotentialSplit
import KS.Stability.Reverse.JointFlankMaterialScale

open Set Filter MeasureTheory SchwartzMap

namespace KS.Stability

/-- Charge the actual material parameter error directly to the
reference potential. The two spatial jet differences remain visible
for the subsequent comparison on the same clamped test. -/
theorem reverse_joint_flank_potential_material_error (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) {t : ℝ} (ht : 0 < t)
    (x M c d r₀ r₁ speed : ℝ) (hM : 1 ≤ M) (hd : 0 ≤ d)
    (hC : |physicalKSHeightSlope φ hφ t x-speed| ≤ M)
    (hL : ∀ y, (M^(-1/3+d))⁻¹*(x-y) ∈ Icc (1 : ℝ) 2 →
      |physicalKSHeightSlope φ hφ t y-speed| ≤ M)
    (hR : ∀ y, (-(M^(-1/3+d)))⁻¹*(x-y) ∈ Icc (1 : ℝ) 2 →
      |physicalKSHeightSlope φ hφ t y-speed| ≤ M) :
    let r := M^(-1/3+d)
    let hr : 0 < r := Real.rpow_pos_of_pos (zero_lt_one.trans_le hM) _
    let K := M^(1-c)
    let U := physicalKSHeightSlope φ hφ
    let m := physicalTwoFlankCenter φ hφ r hr
    let a := physicalTwoFlankAmplitude φ hφ r hr K
    let b := physicalTwoFlankHalfJump φ hφ r hr t x/K
    let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁
    let v := (U t x-m t x)/a t x
    let fp := deriv (flankReferenceProfile r₀ r₁) v
    let C := fun j => ∫ y, |(schwartzDerivative j unitFlankKernel y).re|
    let V := iteratedDeriv 4 (w t) x+iteratedDeriv 2 (w t) x-
      deriv (w t*U t) x-deriv (fun τ => w τ x) t
    let V₀ := iteratedDeriv 4 (w t) x+iteratedDeriv 2 (w t) x-w t x*deriv (U t) x+
      fp*(iteratedDeriv 4 (U t) x+iteratedDeriv 2 (U t) x)/a t x
    |V-V₀| ≤ |fp| * ((1+|v| * |deriv flankAmplitudeFloor b|)*(2*C 4+2*C 2+2*C 1)*M^(4/3+c-d)) := by
  dsimp only
  let r := M^(-1/3+d)
  let K := M^(1-c)
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hr : 0 < r := Real.rpow_pos_of_pos hM0 _
  have hK : 0 < K := Real.rpow_pos_of_pos hM0 _
  let U := physicalKSHeightSlope φ hφ
  let m := physicalTwoFlankCenter φ hφ r hr
  let a := physicalTwoFlankAmplitude φ hφ r hr K
  let b := physicalTwoFlankHalfJump φ hφ r hr t x/K
  let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁
  let fp := deriv (flankReferenceProfile r₀ r₁) ((U t x-m t x)/a t x)
  let v := (U t x-m t x)/a t x
  let C := fun j => ∫ y, |(schwartzDerivative j unitFlankKernel y).re|
  let mat := fun g : ℝ → ℝ → ℝ => deriv (fun τ => g τ x) t+U t x*deriv (g t) x
  have H := physicalTwoFlankWeight_potential_split φ hφ r hr hK r₀ r₁ ht x
  dsimp only at H
  rw [H]
  change |(iteratedDeriv 4 (w t) x+iteratedDeriv 2 (w t) x-w t x*deriv (U t) x+
      fp*(iteratedDeriv 4 (U t) x+iteratedDeriv 2 (U t) x)/a t x+fp*(mat m+v*mat a)/a t x)-
    (iteratedDeriv 4 (w t) x+iteratedDeriv 2 (w t) x-w t x*deriv (U t) x+
      fp*(iteratedDeriv 4 (U t) x+iteratedDeriv 2 (U t) x)/a t x)| ≤ _
  rw [add_sub_cancel_left,abs_div,abs_mul,abs_of_pos (lt_of_lt_of_le hK
    (physicalTwoFlankAmplitude_ge φ hφ r hr hK t x)),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (reverse_joint_flank_material_scale φ hφ ht x M c d v speed hM hd hC hL hR)
    (abs_nonneg fp)


end KS.Stability


