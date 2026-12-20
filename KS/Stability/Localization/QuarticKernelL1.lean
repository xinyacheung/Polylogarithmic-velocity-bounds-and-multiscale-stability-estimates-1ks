import KS.Stability.Localization.QuarticKernelTail
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set
open scoped FourierTransform

namespace KS.Stability

/-- Uniform L¹ bound in the normalized local equation. This covers any
fixed order and, for the interior Duhamel term, the integrable costs
h^(-1/4) and h^(-1/2) for the actual first and second kernels. -/
theorem localQuartic_kernel_integrable (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Ioc (0 : ℝ) 1,
      let K := 𝓕⁻ (localQuarticMultiplier j ε τ)
      Integrable K ∧ (∫ x, ‖K x‖) ≤ C*τ^(-(j : ℝ)/4) := by
  obtain ⟨B,hB,H⟩ := naturalQuartic_inverseFourier_decay j 2
  refine ⟨B*Real.pi,by positivity,?_⟩
  intro ε hε τ hτ
  dsimp only
  let r := τ^(1/4 : ℝ)
  let a := 2*Real.pi*r
  let g := naturalQuarticAngularMultiplier j (ε*r^2)
  let K := 𝓕⁻ (localQuarticMultiplier j ε τ)
  have hr : 0 < r := Real.rpow_pos_of_pos hτ.1 _
  have ha : 0 < a := by dsimp [a]; positivity
  have hr₁ : r ≤ 1 := Real.rpow_le_one hτ.1.le hτ.2 (by norm_num)
  have hr₂ : r^2 ≤ 1 := by simpa using pow_le_pow_left₀ hr.le hr₁ 2
  have hεr : ε*r^2 ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hε.1 (sq_nonneg _),
    by simpa using mul_le_mul hε.2 hr₂ (sq_nonneg _) zero_le_one⟩
  obtain ⟨_,_,HI⟩ := naturalQuartic_frequency_all_orders_L1 j 0
  have hg : Integrable g := by simpa only [g,iteratedDeriv_zero] using (HI (ε*r^2) hεr).1
  have hc : Continuous (𝓕⁻ g) := by
    have hc₀ : Continuous (𝓕 g) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg
    rw [show 𝓕⁻ g = (𝓕 g) ∘ (fun z : ℝ => -z) from funext (Real.fourierInv_eq_fourier_neg g)]
    exact hc₀.comp continuous_neg
  let D := fun x : ℝ => B*(1+x^2)⁻¹
  have hD : Integrable D := integrable_inv_one_add_sq.const_mul B
  have hDb (x : ℝ) : ‖𝓕⁻ g x‖ ≤ D x := by
    have hp := H (ε*r^2) hεr x
    rw [sq_abs] at hp
    change ‖𝓕⁻ g x‖ ≤ B*(1+x^2)⁻¹
    rw [←div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm (1+x^2)] using hp)
  have hgi := hD.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall hDb)
  have hgB := integral_mono hgi.norm hD hDb
  change _ ≤ ∫ x, B*(1+x^2)⁻¹ at hgB
  rw [integral_const_mul,integral_univ_inv_one_add_sq] at hgB
  have hK (x : ℝ) : K x = ((r⁻¹ : ℝ) : ℂ)^j*(a⁻¹ • 𝓕⁻ g (x/a)) :=
    localQuartic_kernel_scale j ε τ x hτ.1
  have hKi : Integrable K := by
    have h := (((hgi.comp_mul_left' (inv_ne_zero ha.ne')).smul (a⁻¹)).const_mul (((r⁻¹ : ℝ) : ℂ)^j))
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    rw [hK]
    simp only [Pi.smul_apply,div_eq_mul_inv,mul_comm x]
  have eq_norm (x : ℝ) : ‖K x‖ = (r⁻¹)^j*a⁻¹*‖𝓕⁻ g (a⁻¹*x)‖ := by
    rw [hK,norm_mul,norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr),abs_of_pos (inv_pos.mpr ha),div_eq_mul_inv,mul_comm x]
    ring
  refine ⟨hKi,?_⟩
  change (∫ x, ‖K x‖) ≤ _
  simp_rw [eq_norm]
  have Hint := Measure.integral_comp_inv_mul_left (fun y => ‖𝓕⁻ g y‖) a
  rw [abs_of_pos ha,smul_eq_mul] at Hint
  rw [integral_const_mul,Hint]
  have hR : (r⁻¹)^j = τ^(-(j : ℝ)/4) := by
    have Hinv : r⁻¹ = τ^(-(1/4) : ℝ) := (Real.rpow_neg hτ.1.le _).symm
    calc
      (r⁻¹)^j = (τ^(-(1/4) : ℝ))^(j : ℝ) := by rw [Hinv,Real.rpow_natCast]
      _ = τ^((-(1/4) : ℝ)*(j : ℝ)) := (Real.rpow_mul hτ.1.le _ _).symm
      _ = _ := by congr 1; ring
  calc
    _ = (r⁻¹)^j*(∫ x, ‖𝓕⁻ g x‖) := by field_simp [ha.ne']
    _ ≤ (r⁻¹)^j*(B*Real.pi) := mul_le_mul_of_nonneg_left hgB (pow_nonneg (inv_nonneg.mpr hr.le) j)
    _ = _ := by rw [hR,mul_comm]


end KS.Stability
