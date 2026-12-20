import KS.Stability.PhysicalSpace.FlankMaterialParameters
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Set Filter MeasureTheory SchwartzMap

namespace KS.Stability

/-- At the physical scale of 7441, each exact sampling cost fits into
the claimed single material exponent. The estimate uses the real
two-flank local parameters and never spends a global slope bound. -/
theorem physicalTwoFlank_material_parameter_scale (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) {t : ℝ} (ht : 0 < t)
    (x M c d v : ℝ) (hM : 1 ≤ M) (hd : 0 ≤ d)
    (hC : |physicalKSHeightSlope φ hφ t x| ≤ M)
    (hL : ∀ y, (M^(-1/3+d))⁻¹*(x-y) ∈ Icc (1 : ℝ) 2 →
      |physicalKSHeightSlope φ hφ t y| ≤ M)
    (hR : ∀ y, (-(M^(-1/3+d)))⁻¹*(x-y) ∈ Icc (1 : ℝ) 2 →
      |physicalKSHeightSlope φ hφ t y| ≤ M) :
    let r := M^(-1/3+d)
    let hr : 0 < r := Real.rpow_pos_of_pos (zero_lt_one.trans_le hM) _
    let K := M^(1-c)
    let U := physicalKSHeightSlope φ hφ
    let m := physicalTwoFlankCenter φ hφ r hr
    let a := physicalTwoFlankAmplitude φ hφ r hr K
    let b := physicalTwoFlankHalfJump φ hφ r hr t x/K
    let C := fun j => ∫ y, |(schwartzDerivative j unitFlankKernel y).re|
    let mat := fun g : ℝ → ℝ → ℝ => deriv (fun τ => g τ x) t+U t x*deriv (g t) x
    |mat m+v*mat a|/a t x ≤
      (1+|v| * |deriv flankAmplitudeFloor b|)*(C 4+C 2+3*C 1/2)*M^(4/3+c-d) := by
  dsimp only
  let r := M^(-1/3+d)
  let K := M^(1-c)
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hr : 0 < r := Real.rpow_pos_of_pos hM0 _
  have hK : 0 < K := Real.rpow_pos_of_pos hM0 _
  let U := physicalKSHeightSlope φ hφ
  let C := fun j => ∫ y, |(schwartzDerivative j unitFlankKernel y).re|
  have hCn (j : ℕ) : 0 ≤ C j := integral_nonneg (fun _ => abs_nonneg _)
  let b := physicalTwoFlankHalfJump φ hφ r hr t x/K
  let B := 1+|v| * |deriv flankAmplitudeFloor b|
  have hB : 0 ≤ B := by positivity
  have h := physicalTwoFlank_material_parameter_bound φ hφ r hr hK ht x M (U t x) v hL hR
  apply h.trans
  change B*(M*(|r|⁻¹)^4*C 4+M*(|r|⁻¹)^2*C 2+M^2*|r|⁻¹*C 1/2+
    |U t x| *(M*|r|⁻¹*C 1))/K ≤ _
  rw [abs_of_pos hr]
  have hInv : r⁻¹ = M^(1/3-d) := by
    change (M^(-1/3+d))⁻¹ = _
    rw [← Real.rpow_neg hM0.le]
    congr 1
    ring
  have hscale (p : ℕ) (j : ℕ) :
      M^p*(r⁻¹)^j = M^((p : ℝ)+(1/3-d)*(j : ℝ)) := by
    rw [hInv,← Real.rpow_natCast M p, ← Real.rpow_natCast (M^(1/3-d)) j,
      ← Real.rpow_mul hM0.le,← Real.rpow_add hM0]
  have h4 : M*(r⁻¹)^4 ≤ M^(7/3-d) := by
    simpa only [pow_one,Nat.cast_ofNat,Nat.cast_one] using
      (hscale 1 4).le.trans (Real.rpow_le_rpow_of_exponent_le hM (by push_cast; linarith))
  have h2 : M*(r⁻¹)^2 ≤ M^(7/3-d) := by
    simpa only [pow_one,Nat.cast_ofNat,Nat.cast_one] using
      (hscale 1 2).le.trans (Real.rpow_le_rpow_of_exponent_le hM (by push_cast; linarith))
  have h1 : M^2*r⁻¹ ≤ M^(7/3-d) := by
    simpa only [pow_one,Nat.cast_ofNat,Nat.cast_one] using
      (hscale 2 1).le.trans (Real.rpow_le_rpow_of_exponent_le hM (by push_cast; linarith))
  have hU1 : |U t x| *(M*r⁻¹*C 1) ≤ M^(7/3-d)*C 1 := by
    calc
      _ ≤ M*(M*r⁻¹*C 1) := mul_le_mul_of_nonneg_right hC (by positivity)
      _ = M^2*r⁻¹*C 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (hCn 1)
  have hsum : M*(r⁻¹)^4*C 4+M*(r⁻¹)^2*C 2+M^2*r⁻¹*C 1/2+
      |U t x| *(M*r⁻¹*C 1) ≤ (C 4+C 2+3*C 1/2)*M^(7/3-d) := by
    calc
      _ ≤ M^(7/3-d)*C 4+M^(7/3-d)*C 2+M^(7/3-d)*C 1/2+M^(7/3-d)*C 1 :=
        add_le_add (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_right h4 (hCn 4)) (mul_le_mul_of_nonneg_right h2 (hCn 2)))
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (hCn 1)) (by norm_num))) hU1
      _ = _ := by ring
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hB) hK.le).trans_eq
  change B*((C 4+C 2+3*C 1/2)*M^(7/3-d))/M^(1-c) = _
  rw [← mul_assoc,mul_div_assoc,← Real.rpow_sub hM0]
  congr 2
  ring


end KS.Stability
