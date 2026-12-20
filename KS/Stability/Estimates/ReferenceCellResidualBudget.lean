import KS.Stability.PhysicalSpace.FlankWeakClampedForm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set MeasureTheory

namespace KS.Stability

/-- Charge the two signed coefficient errors on one complete physical
cell. The coefficient of the selected second-derivative budget is the
input η, while all remaining cost multiplies the same local mass. -/
theorem reference_cell_residual_budget (P e₂ e₀ : ℝ → ℝ)
    {l u : ℝ} (hlu : l ≤ u)
    (hP : Differentiable ℝ P) (hPac : AbsolutelyContinuousOnInterval P l u)
    (hDac : AbsolutelyContinuousOnInterval (deriv P) l u)
    (hl : P l = 0) (hu : P u = 0)
    (hP₂ : IntervalIntegrable (fun x => (P x)^2) volume l u)
    (hD₂ : IntervalIntegrable (fun x => (deriv P x)^2) volume l u)
    (hQ₂ : IntervalIntegrable (fun x => (deriv (deriv P) x)^2) volume l u)
    (hMix : IntervalIntegrable (fun x => P x*deriv (deriv P) x) volume l u)
    (hErr : IntervalIntegrable (fun x => 2*e₂ x*(deriv P x)^2-e₀ x*(P x)^2/2) volume l u)
    (C₂ C₀ η : ℝ) (hη : 0 < η) (_hC₂ : 0 ≤ C₂)
    (h₂ : ∀ᵐ x : ℝ, x ∈ Ioc l u → |e₂ x| ≤ C₂)
    (h₀ : ∀ᵐ x : ℝ, x ∈ Ioc l u → |e₀ x| ≤ C₀) :
    (∫ x in l..u, 2*e₂ x*(deriv P x)^2-e₀ x*(P x)^2/2) ≤
      η*(∫ x in l..u, (deriv (deriv P) x)^2)+(C₂^2/η+C₀/2)*(∫ x in l..u, (P x)^2) := by
  let D := deriv P
  let Q := deriv D
  have ha := hPac.fun_mul hDac
  have he : ∀ᵐ x ∂volume, x ∈ uIoc l u →
      deriv (fun x => P x*D x) x = (D x)^2+P x*Q x := by
    filter_upwards [hDac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with x hx hx'
    have hD : DifferentiableAt ℝ D x := hx (mem_Icc_of_Ioc hx')
    exact (((hP x).hasDerivAt.fun_mul hD.hasDerivAt).deriv).trans (by dsimp only [D,Q]; ring)
  have hflux : (∫ x in l..u, (D x)^2+P x*Q x) = 0 := by
    have H := (intervalIntegral.integral_congr_ae he).symm.trans ha.integral_deriv_eq_sub
    simpa only [hl,hu,zero_mul,sub_self] using H
  have hsub : (∫ x in l..u, (D x)^2) = -(∫ x in l..u, P x*Q x) := by
    rw [intervalIntegral.integral_add hD₂ hMix] at hflux
    linarith
  have hbasic :
      (∫ x in l..u, 2*e₂ x*(D x)^2-e₀ x*(P x)^2/2) ≤
        ∫ x in l..u, 2*C₂*(D x)^2+(C₀/2)*(P x)^2 := by
    rw [intervalIntegral.integral_of_le hlu,intervalIntegral.integral_of_le hlu]
    apply MeasureTheory.integral_mono_ae hErr.1
      (((hD₂.const_mul (2*C₂)).add (hP₂.const_mul (C₀/2))).1)
    change ∀ᵐ x ∂(volume.restrict (Ioc l u)), 2*e₂ x*(D x)^2-e₀ x*(P x)^2/2 ≤
      2*C₂*(D x)^2+(C₀/2)*(P x)^2
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [h₂,h₀] with x hx hy
    intro hi
    have A := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hx hi)) (sq_nonneg (D x))
    have B := mul_le_mul_of_nonneg_right ((neg_le_abs _).trans (hy hi)) (sq_nonneg (P x))
    linarith only [A,B]
  have hYoung :
      -(2*C₂)*(∫ x in l..u, P x*Q x) ≤
        η*(∫ x in l..u, (Q x)^2)+(C₂^2/η)*(∫ x in l..u, (P x)^2) := by
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hQ₂.const_mul η) (hP₂.const_mul (C₂^2/η))]
    apply intervalIntegral.integral_mono_on hlu (hMix.const_mul _) ((hQ₂.const_mul _).add (hP₂.const_mul _))
    intro x _
    apply (mul_le_mul_iff_right₀ hη).mp
    calc
      _ ≤ η^2*(Q x)^2+C₂^2*(P x)^2 :=
        by nlinarith only [sq_nonneg (η*Q x+C₂*P x)]
      _ = _ := by field_simp [hη.ne']; ring
  rw [intervalIntegral.integral_add (hD₂.const_mul _) (hP₂.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hsub] at hbasic
  have H := add_le_add_right hYoung ((C₀/2)*(∫ x in l..u, (P x)^2))
  exact hbasic.trans (by linarith [H])


end KS.Stability
