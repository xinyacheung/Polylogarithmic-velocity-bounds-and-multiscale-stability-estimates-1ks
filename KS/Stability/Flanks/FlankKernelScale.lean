import KS.Stability.PhysicalSpace.FlankSpatialJets
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

/-- A signed spatial dilation of a fixed Schwartz flank kernel. The
absolute Jacobian keeps both orientations at the same mass. -/
noncomputable def scaleFlankKernel (ρ : Schwartz) (r : ℝ) (hr : r ≠ 0) : Schwartz :=
  ((|r|⁻¹ : ℝ) : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 r⁻¹ (inv_ne_zero hr))) ρ

theorem scaleFlankKernel_apply (ρ : Schwartz) (r : ℝ) (hr : r ≠ 0) (x : ℝ) :
    scaleFlankKernel ρ r hr x = ((|r|⁻¹ : ℝ) : ℂ)*ρ (r⁻¹*x) := by
  simp [scaleFlankKernel,ContinuousLinearEquiv.unitsEquivAut_apply, mul_comm]

theorem scaleFlankKernel_hasCompactSupport (ρ : Schwartz) (r : ℝ) (hr : r ≠ 0)
    (hc : HasCompactSupport (ρ : ℝ → ℂ)) :
    HasCompactSupport (scaleFlankKernel ρ r hr : ℝ → ℂ) := by
  have H := hc.comp_smul (inv_ne_zero hr)
  change HasCompactSupport (fun x : ℝ => ρ (r⁻¹*x)) at H
  rw [funext (scaleFlankKernel_apply ρ r hr)]
  exact H.mul_left

theorem scaleFlankKernel_mass (ρ : Schwartz) (r : ℝ) (hr : r ≠ 0) :
    (∫ x, (scaleFlankKernel ρ r hr x).re) = ∫ x, (ρ x).re := by
  simp_rw [scaleFlankKernel_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [integral_const_mul,Measure.integral_comp_inv_mul_left (fun x => (ρ x).re) r]
  simp only [smul_eq_mul,← mul_assoc,inv_mul_cancel₀ (abs_ne_zero.mpr hr),one_mul]

theorem scaleFlankKernel_real_jet (ρ : Schwartz) (r : ℝ) (hr : r ≠ 0) (n : ℕ) (x : ℝ) :
    (schwartzDerivative n (scaleFlankKernel ρ r hr) x).re =
      |r|⁻¹*(r⁻¹)^n*(schwartzDerivative n ρ (r⁻¹*x)).re := by
  rw [show (schwartzDerivative n (scaleFlankKernel ρ r hr) x) =
    iteratedDeriv n (scaleFlankKernel ρ r hr : ℝ → ℂ) x from
      congrFun (schwartzDerivative_coe n (scaleFlankKernel ρ r hr)) x]
  rw [funext (scaleFlankKernel_apply ρ r hr),iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_smul (ρ.smooth n) r⁻¹]
  change (((|r|⁻¹ : ℝ) : ℂ)*((r⁻¹)^n • iteratedDeriv n (ρ : ℝ → ℂ) (r⁻¹*x))).re = _
  rw [← congrFun (schwartzDerivative_coe n ρ) (r⁻¹*x)]
  simp only [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [mul_assoc]

/-- Every derivative of the actual scaled kernel has the exact L¹
dilation cost needed in the sampled parameter bounds. -/
theorem scaleFlankKernel_real_jet_L1 (ρ : Schwartz) (r : ℝ) (hr : r ≠ 0) (n : ℕ) :
    (∫ x, |(schwartzDerivative n (scaleFlankKernel ρ r hr) x).re|) =
      (|r|⁻¹)^n*(∫ x, |(schwartzDerivative n ρ x).re|) := by
  simp_rw [scaleFlankKernel_real_jet,abs_mul,abs_pow,abs_inv,abs_abs]
  rw [integral_const_mul,Measure.integral_comp_inv_mul_left (fun x => |(schwartzDerivative n ρ x).re|) r,smul_eq_mul]
  have h : |r|⁻¹ * (|r|⁻¹)^n * |r| = (|r|⁻¹)^n := by
    calc
      _ = (|r|⁻¹*|r|)*(|r|⁻¹)^n := by ring
      _ = _ := by rw [inv_mul_cancel₀ (abs_ne_zero.mpr hr),one_mul]
  rw [← mul_assoc,h]


end KS.Stability