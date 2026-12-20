import KS.Stability.Localization.LateBoxMasses
open Set MeasureTheory Filter
open scoped Topology
namespace KS.Stability
/-- Fixed late subbox of the compactness limit: the physical fourth-error
integral is divided by l². The fixed radius precedes the sequence limit. -/
theorem local_terminal_subbox_error (l c : ℝ) (hl : 0<l) (e : ℕ → ℝ → ℝ → ℝ)
    (conv : Tendsto (fun n => ∫ t in -l..0,∫ x in c-l..c+l,e n t x) atTop (𝓝 0)) :
    let μ := (volume.restrict (Ioc (-1:ℝ) 0)).prod (volume.restrict (Ioc (-1:ℝ) 1))
    (∀ n,Integrable (fun z : ℝ × ℝ => e n (l*z.1) (c+l*z.2)) μ) →
    ∀ᶠ n in atTop,(∫ z,e n (l*z.1) (c+l*z.2) ∂μ)≤1 := by
  intro μ hi
  have tim : (-1:ℝ)≤0 := by norm_num
  have sp : (-1:ℝ)≤1 := by norm_num
  have iden (n : ℕ) : (∫ z,e n (l*z.1) (c+l*z.2) ∂μ)=
      l⁻¹*l⁻¹*(∫ t in -l..0,∫ x in c-l..c+l,e n t x) := by
    rw [integral_prod _ (hi n)]
    rw [←intervalIntegral.integral_of_le tim]
    simp_rw [←intervalIntegral.integral_of_le sp]
    simp_rw [intervalIntegral.integral_comp_add_mul _ hl.ne' c,smul_eq_mul,mul_neg_one,mul_one,←sub_eq_add_neg]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left (fun t => ∫ x in c-l..c+l,e n t x) hl.ne']
    simp [smul_eq_mul,mul_assoc]
  have small := conv.eventually_lt_const (show 0<l*l by positivity)
  filter_upwards [small] with n hn
  rw [iden]
  calc _ ≤ l⁻¹*l⁻¹*(l*l) := mul_le_mul_of_nonneg_left hn.le (by positivity)
       _ = 1 := by field_simp [hl.ne']
end KS.Stability

