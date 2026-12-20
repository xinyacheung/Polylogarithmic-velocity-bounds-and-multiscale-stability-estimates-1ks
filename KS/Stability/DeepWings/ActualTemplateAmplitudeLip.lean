import KS.Stability.DeepWings.ActualFixedPureTemplate

open Set Filter MeasureTheory SchwartzMap
open scoped ContDiff
namespace KS.Stability

/-- Uniform in the frozen phase and receiver. In particular the
absolute continuity of the true sampled amplitude gives the expected
time price even when the minimizing phase itself has no derivative. -/
theorem actual_deep_wing_fixed_phase_amplitude_lip
    (Φ : ℝ→ℝ) (cf : ContDiff ℝ 1 Φ) {B K : ℝ} (_Bp : 0≤B)
    (coef : ∀ y,|Φ y+y*deriv Φ y/3|≤B) (x ξ : ℝ) :
    ∀ k∈Icc (0:ℝ) K,∀ l∈Icc (0:ℝ) K,
      |k^3*Φ (k*(x-ξ))-l^3*Φ (l*(x-ξ))|≤(3*K^2*B)*|k-l| := by
  let F := fun k : ℝ=>k^3*Φ (k*(x-ξ))
  have dd (k : ℝ) :
      HasDerivAt F (3*k^2*(Φ (k*(x-ξ))+k*(x-ξ)*deriv Φ (k*(x-ξ))/3)) k := by
    have H := actual_deep_wing_fixed_template_time_jet Φ (fun _=>0) id
      (m₁:=0) (k₁:=1) (ξ:=ξ) (x:=x) (hasDerivAt_const _ _) (hasDerivAt_id k)
      (cf.differentiable (by decide) _)
    simpa only [F,id_eq,zero_add,mul_one] using H
  have Bnd (k : ℝ) (hk : k∈Icc (0:ℝ) K) :
      ‖3*k^2*(Φ (k*(x-ξ))+k*(x-ξ)*deriv Φ (k*(x-ξ))/3)‖≤3*K^2*B := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0≤3*k^2)]
    have hk₂ := pow_le_pow_left₀ hk.1 hk.2 2
    exact mul_le_mul (mul_le_mul_of_nonneg_left hk₂ (by norm_num)) (coef _) (abs_nonneg _) (by positivity)
  intro k hk l hl
  simpa only [F,Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (dd z).hasDerivWithinAt) Bnd (convex_Icc 0 K) hl hk

/-- The exponentially small derivative of the same normalized pure
profile gives the required globally uniform amplitude coefficient. -/
theorem actual_deep_wing_amplitude_coefficient_of_tail (Φ : ℝ→ℝ) {M D γ : ℝ}
    (gp : 0<γ) (Dp : 0≤D) (cap : ∀ y,|Φ y|≤M)
    (tail : ∀ y,|deriv Φ y|≤D*Real.exp (-γ*|y|)) :
    ∀ y, |Φ y+y*deriv Φ y/3|≤M+D/(3*γ) := by
  intro y
  have kb : (γ*|y|)*Real.exp (-γ*|y|)≤1 := by
    have key : γ*|y|≤Real.exp (γ*|y|) :=
      (le_add_of_nonneg_right (show (0:ℝ)≤1 by norm_num)).trans (Real.add_one_le_exp _)
    have R := mul_le_mul_of_nonneg_right key (Real.exp_pos (-γ*|y|)).le
    rw [←Real.exp_add,show γ*|y|+(-γ*|y|)=0 by ring,Real.exp_zero] at R
    exact R
  have d : |y| *Real.exp (-γ*|y|)≤γ⁻¹ := by
    apply le_of_mul_le_mul_left _ gp
    calc
      _ = (γ*|y|)*Real.exp (-γ*|y|) := by ring
      _ ≤ 1 := kb
      _ = γ*γ⁻¹ := (mul_inv_cancel₀ gp.ne').symm
  refine (abs_add_le ..).trans ?_
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<3),abs_mul]
  have z := mul_le_mul_of_nonneg_left (tail y) (abs_nonneg y)
  have w := mul_le_mul_of_nonneg_left d Dp
  nlinarith only [z,w,cap y,show D/(3*γ)=D*γ⁻¹/3 by field_simp [gp.ne']]

end KS.Stability
