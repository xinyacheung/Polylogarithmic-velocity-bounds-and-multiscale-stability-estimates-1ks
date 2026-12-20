import KS.Stability.PhysicalSpace.ActualCutoffSourceRegularity
import KS.Stability.Localization.QuarticBoundedConvolution
import KS.Stability.Localization.QuarticCutoffShellRate

open MeasureTheory Set Filter
open scoped FourierTransform ContDiff

namespace KS.Stability

private theorem norm_integral_three {u v w : ℝ → ℂ}
    (hu : Integrable u) (hv : Integrable v) (hw : Integrable w) :
    ‖∫ y,u y+v y+w y‖ ≤ ‖∫ y,u y‖+‖∫ y,v y‖+‖∫ y,w y‖ := by
  change ‖∫ y,(u+v) y+w y‖ ≤ _
  rw [integral_add (hu.add hv) hw]
  simp only [Pi.add_apply,integral_add hu hv]
  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

/-- The original nonlinear source at the center only costs the
second-order kernel. The other summands are supported on the cutoff
shell, even in the slots carrying three and four derivatives. -/
theorem localQuartic_first_source_rates (χ : ℝ → ℝ) (hχ : ContDiff ℝ 4 χ)
    (hone : ∀ x ∈ Ioo (-1 : ℝ) 1, χ x = 1)
    (hzero : ∀ x ∉ Icc (-2 : ℝ) 2, χ x = 0)
    (hχ₀ : ∀ x, |χ x| ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Ioc (0 : ℝ) 1,
      ∀ (v : ℝ → ℝ), Continuous v → (∀ y ∈ Icc (-2 : ℝ) 2, |v y| ≤ 1) →
      ∀ x ∈ Icc (-(1/2) : ℝ) (1/2 : ℝ), ∀ i : Fin 4,
      ‖∫ y, 𝓕⁻ (localQuarticMultiplier (1+i.val) ε τ) (x-y) *
          (realLocalCutoffSource ε χ v i y : ℂ)‖ ≤ C*(1+τ^(-1/2 : ℝ)) := by
  obtain ⟨C₀,hC₀,H₀⟩ := localQuartic_cutoff_shell_rate χ hχ hone hzero 4 1 (by decide) le_rfl
  obtain ⟨C₁,hC₁,H₁⟩ := localQuartic_cutoff_shell_rate χ hχ hone hzero 2 1 (by decide) (by decide)
  obtain ⟨C₂,hC₂,H₂⟩ := localQuartic_cutoff_shell_rate χ hχ hone hzero 1 1 (by decide) (by decide)
  obtain ⟨C₃,hC₃,H₃⟩ := localQuartic_cutoff_shell_rate χ hχ hone hzero 3 2 (by decide) (by decide)
  obtain ⟨C₄,hC₄,H₄⟩ := localQuartic_cutoff_shell_rate χ hχ hone hzero 1 2 (by decide) (by decide)
  obtain ⟨C₅,hC₅,H₅⟩ := localQuartic_cutoff_shell_rate χ hχ hone hzero 2 3 (by decide) (by decide)
  obtain ⟨C₆,hC₆,H₆⟩ := localQuartic_cutoff_shell_rate χ hχ hone hzero 1 4 (by decide) (by decide)
  obtain ⟨C₇,hC₇,H₇⟩ := localQuartic_bounded_convolution 2
  let C := C₀+C₁+C₂/2+4*C₃+2*C₄+6*C₅+4*C₆+C₇/2
  have hc : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hc,?_⟩
  intro ε hε τ hτ v hv hA x hx i
  let K := fun n : ℕ => fun y => 𝓕⁻ (localQuarticMultiplier n ε τ) (x-y)
  let F := fun m n : ℕ => fun y => K n y*((iteratedDeriv m χ y*v y : ℝ) : ℂ)
  obtain ⟨i₀,n₀⟩ : Integrable (F 4 1) ∧ ‖∫ y,F 4 1 y‖ ≤ C₀ := H₀ ε hε τ hτ v hv hA x hx
  obtain ⟨i₁,n₁⟩ : Integrable (F 2 1) ∧ ‖∫ y,F 2 1 y‖ ≤ C₁ := H₁ ε hε τ hτ v hv hA x hx
  have hA₂ (y : ℝ) (hy : y ∈ Icc (-2 : ℝ) 2) : |(v y)^2| ≤ 1 := by
    rw [abs_pow]
    nlinarith only [hA y hy,abs_nonneg (v y),mul_le_mul (hA y hy) (hA y hy) (abs_nonneg (v y)) zero_le_one]
  let S := fun y => K 1 y*((iteratedDeriv 1 χ y*(v y)^2 : ℝ) : ℂ)
  obtain ⟨i₂,n₂⟩ : Integrable S ∧ ‖∫ y,S y‖ ≤ C₂ :=
    H₂ ε hε τ hτ (fun y => (v y)^2) (hv.pow 2) hA₂ x hx
  obtain ⟨i₃,n₃⟩ : Integrable (F 3 2) ∧ ‖∫ y,F 3 2 y‖ ≤ C₃ := H₃ ε hε τ hτ v hv hA x hx
  obtain ⟨i₄,n₄⟩ : Integrable (F 1 2) ∧ ‖∫ y,F 1 2 y‖ ≤ C₄ := H₄ ε hε τ hτ v hv hA x hx
  obtain ⟨i₅,n₅⟩ : Integrable (F 2 3) ∧ ‖∫ y,F 2 3 y‖ ≤ C₅ := H₅ ε hε τ hτ v hv hA x hx
  obtain ⟨i₆,n₆⟩ : Integrable (F 1 4) ∧ ‖∫ y,F 1 4 y‖ ≤ C₆ := H₆ ε hε τ hτ v hv hA x hx
  let w := fun y => ((χ y*(v y)^2 : ℝ) : ℂ)
  have hw : Continuous w := Complex.continuous_ofReal.comp (hχ.continuous.mul (hv.pow 2))
  have hBW (y : ℝ) : ‖w y‖ ≤ 1 := by
    by_cases hy : y ∈ Icc (-2 : ℝ) 2
    · change ‖((χ y*(v y)^2 : ℝ) : ℂ)‖ ≤ 1
      rw [Complex.norm_real,Real.norm_eq_abs,abs_mul]
      exact (mul_le_mul (hχ₀ y) (hA₂ y hy) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    · simp [w,hzero y hy]
  obtain ⟨i₇,n₇⟩ := H₇ ε hε τ hτ w 1 zero_le_one hw.aestronglyMeasurable
    (Eventually.of_forall hBW) x
  let N := fun y => K 2 y*w y
  have iN : Integrable N := i₇
  have nN : ‖∫ y,N y‖ ≤ C₇*τ^(-1/2 : ℝ) := by
    change ‖∫ y,N y‖ ≤ C₇*1*τ^(-(2 : ℝ)/4) at n₇
    rwa [mul_one,show (-(2 : ℝ)/4) = (-1/2 : ℝ) by norm_num] at n₇
  let T := τ^(-1/2 : ℝ)
  have hT : 0 ≤ T := Real.rpow_nonneg hτ.1.le _
  have hCe (A : ℝ) (hA : 0 ≤ A) (hle : A ≤ C) : A ≤ C*(1+T) := by
    nlinarith only [hle,mul_nonneg hc hT]
  fin_cases i
  · have eq : (fun y => 𝓕⁻ (localQuarticMultiplier (1+(0 : Fin 4).val) ε τ) (x-y) *
      (realLocalCutoffSource ε χ v 0 y : ℂ)) =
        fun y => (-1 : ℂ)*F 4 1 y+(-(ε : ℂ))*F 2 1 y+(1/2 : ℂ)*S y := by
      funext y
      change K 1 y*((-iteratedDeriv 4 χ y*v y-ε*iteratedDeriv 2 χ y*v y+deriv χ y*(v y)^2/2 : ℝ) : ℂ) = _
      simp only [F,S,iteratedDeriv_one]
      push_cast
      ring
    change ‖∫ y, 𝓕⁻ (localQuarticMultiplier (1+(0 : Fin 4).val) ε τ) (x-y) *
      (realLocalCutoffSource ε χ v 0 y : ℂ)‖ ≤ _
    rw [eq]
    apply (norm_integral_three (i₀.const_mul (-1 : ℂ)) (i₁.const_mul (-(ε : ℂ))) (i₂.const_mul (1/2 : ℂ))).trans
    simp only [integral_const_mul,norm_mul,norm_neg,norm_one,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hε.1]
    have hn : ‖(1/2 : ℂ)‖ = 1/2 := by rw [norm_div,norm_one]; norm_num
    rw [hn]
    have h₁ := mul_le_mul hε.2 n₁ (norm_nonneg _) zero_le_one
    have h₂ := mul_le_mul_of_nonneg_left n₂ (by norm_num : (0 : ℝ) ≤ 1/2)
    apply (show _ ≤ C₀+C₁+C₂/2 by linarith only [n₀,h₁,h₂]).trans
    exact hCe _ (by positivity) (by dsimp [C]; linarith)
  · have eq : (fun y => 𝓕⁻ (localQuarticMultiplier (1+(1 : Fin 4).val) ε τ) (x-y) *
      (realLocalCutoffSource ε χ v 1 y : ℂ)) =
        fun y => 4*F 3 2 y+((2*ε : ℝ) : ℂ)*F 1 2 y+(-1/2 : ℂ)*N y := by
      funext y
      change K 2 y*((4*iteratedDeriv 3 χ y*v y+2*ε*deriv χ y*v y-χ y*(v y)^2/2 : ℝ) : ℂ) = _
      simp only [F,N,w,iteratedDeriv_one]
      push_cast
      ring
    change ‖∫ y, 𝓕⁻ (localQuarticMultiplier (1+(1 : Fin 4).val) ε τ) (x-y) *
      (realLocalCutoffSource ε χ v 1 y : ℂ)‖ ≤ _
    rw [eq]
    apply (norm_integral_three (i₃.const_mul 4) (i₄.const_mul ((2*ε : ℝ) : ℂ)) (iN.const_mul (-1/2 : ℂ))).trans
    simp only [integral_const_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)),abs_of_nonneg hε.1]
    have hn : ‖(-1/2 : ℂ)‖ = 1/2 := by rw [norm_div,norm_neg,norm_one]; norm_num
    have hn₄ : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [hn,hn₄]
    have h₄ := mul_le_mul (show 2*ε ≤ 2 by linarith [hε.2]) n₄ (norm_nonneg _) (by norm_num)
    have h₅ : C₇/2 ≤ C := by dsimp [C]; linarith
    have h₆ : 4*C₃+2*C₄ ≤ C := by dsimp [C]; linarith
    change _ ≤ C*(1+T)
    have hN := mul_le_mul_of_nonneg_left nN (by norm_num : (0 : ℝ) ≤ 1/2)
    change (1/2)*‖∫ y,N y‖ ≤ (1/2)*(C₇*T) at hN
    linarith only [n₃,h₄,hN,h₆,mul_le_mul_of_nonneg_right h₅ hT]
  · have eq : (fun y => 𝓕⁻ (localQuarticMultiplier (1+(2 : Fin 4).val) ε τ) (x-y) *
      (realLocalCutoffSource ε χ v 2 y : ℂ)) = fun y => (-6 : ℂ)*F 2 3 y := by
      funext y
      change K 3 y*↑(-6*iteratedDeriv 2 χ y*v y) = _
      simp only [F]
      push_cast
      ring
    change ‖∫ y, 𝓕⁻ (localQuarticMultiplier (1+(2 : Fin 4).val) ε τ) (x-y) *
      (realLocalCutoffSource ε χ v 2 y : ℂ)‖ ≤ _
    rw [eq,integral_const_mul,norm_mul,norm_neg]
    have hn : ‖(6 : ℂ)‖ = 6 := by norm_num
    rw [hn]
    exact (mul_le_mul_of_nonneg_left n₅ (by norm_num)).trans (hCe _ (by positivity) (by dsimp [C]; linarith))
  · have eq : (fun y => 𝓕⁻ (localQuarticMultiplier (1+(3 : Fin 4).val) ε τ) (x-y) *
      (realLocalCutoffSource ε χ v 3 y : ℂ)) = fun y => (4 : ℂ)*F 1 4 y := by
      funext y
      change K 4 y*↑(4*deriv χ y*v y) = _
      simp only [F,iteratedDeriv_one]
      push_cast
      ring
    change ‖∫ y, 𝓕⁻ (localQuarticMultiplier (1+(3 : Fin 4).val) ε τ) (x-y) *
      (realLocalCutoffSource ε χ v 3 y : ℂ)‖ ≤ _
    rw [eq,integral_const_mul,norm_mul]
    have hn : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [hn]
    exact (mul_le_mul_of_nonneg_left n₆ (by norm_num)).trans (hCe _ (by positivity) (by dsimp [C]; linarith))


end KS.Stability
