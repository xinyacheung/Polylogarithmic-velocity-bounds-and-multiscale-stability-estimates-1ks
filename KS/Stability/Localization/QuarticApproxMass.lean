import KS.Stability.Localization.QuarticBoundedConvolution
import Mathlib.Analysis.Fourier.Inversion

open MeasureTheory Set Filter
open scoped FourierTransform

namespace KS.Stability

/-- The nonpositive quartic kernel has exact total mass one. No
pointwise positivity is used in the approximate-identity argument. -/
theorem localQuartic_kernel_zero_mass (ε : ℝ) (hε : ε ∈ Icc (0 : ℝ) 1)
    (τ : ℝ) (hτ : τ ∈ Ioc (0 : ℝ) 1) :
    (∫ y, 𝓕⁻ (localQuarticMultiplier 0 ε τ) y) = 1 := by
  let r := τ^(1/4 : ℝ)
  let a := 2*Real.pi*r
  let m := localQuarticMultiplier 0 ε τ
  let g := naturalQuarticAngularMultiplier 0 (ε*r^2)
  have hr : 0 < r := Real.rpow_pos_of_pos hτ.1 _
  have ha : 0 < a := by dsimp [a]; positivity
  have hr₁ : r ≤ 1 := Real.rpow_le_one hτ.1.le hτ.2 (by norm_num)
  have hr₂ : r^2 ≤ 1 := by simpa using pow_le_pow_left₀ hr.le hr₁ 2
  have hb : ε*r^2 ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hε.1 (sq_nonneg _),
    by simpa using mul_le_mul hε.2 hr₂ (sq_nonneg _) zero_le_one⟩
  have hscale : m = fun y => g (a*y) := by
    funext y
    have hr₄ : r^4 = τ := by
      simpa [r,one_div] using Real.rpow_inv_natCast_pow hτ.1.le (show (4 : ℕ) ≠ 0 by decide)
    have h : -τ*((2*Real.pi*y)^4-ε*(2*Real.pi*y)^2) = -(a*y)^4+ε*r^2*(a*y)^2 := by
      rw [←hr₄]; dsimp [a]; ring
    simp only [m,g,localQuarticMultiplier,naturalQuarticAngularMultiplier,pow_zero,one_mul,h]
  obtain ⟨_,_,HG⟩ := naturalQuartic_frequency_all_orders_L1 0 0
  have hg : Integrable g := by simpa only [g,iteratedDeriv_zero] using (HG (ε*r^2) hb).1
  have hm : Integrable m := by rw [hscale]; exact hg.comp_mul_left' ha.ne'
  have hc : Continuous m := by
    unfold m localQuarticMultiplier
    simp only [pow_zero,one_mul]
    exact Complex.continuous_ofReal.comp (by fun_prop)
  obtain ⟨_,_,H⟩ := localQuartic_kernel_integrable 0
  have hK : Integrable (𝓕⁻ m) := (H ε hε τ hτ).1
  have hF : Integrable (𝓕 m) := by
    simpa only [neg_mul,one_mul,Real.fourierInv_eq_fourier_neg,neg_neg] using
      hK.comp_mul_left' (show (-1 : ℝ) ≠ 0 by norm_num)
  have h := congrFun (hc.fourier_fourierInv_eq hm hF) 0
  rw [Real.fourier_eq'] at h
  simpa [m,localQuarticMultiplier,zero_mul,mul_zero] using h

/-- Off-diagonal mass goes to zero at a rate uniform in the normalized
second-order coefficient. This also accounts for the kernel's signed
tails at the physical terminal heat regularization. -/
theorem localQuartic_zero_kernel_tail_mass (d : ℝ) (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Ioc (0 : ℝ) 1,
      (∫ y in {y : ℝ | d ≤ |y|},‖𝓕⁻ (localQuarticMultiplier 0 ε τ) y‖) ≤
        C*τ^(1/4 : ℝ) := by
  obtain ⟨B,hB,H⟩ := localQuartic_kernel_off_diagonal 0 2 (by decide)
  obtain ⟨_,_,HK⟩ := localQuartic_kernel_integrable 0
  let A := B*(1+(d^2)⁻¹)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A*Real.pi,by positivity,?_⟩
  intro ε hε τ hτ
  let S := {y : ℝ | d ≤ |y|}
  let r := τ^(1/4 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos hτ.1 _
  let f := fun y : ℝ => ‖𝓕⁻ (localQuarticMultiplier 0 ε τ) y‖
  let g := fun y : ℝ => A*r*(1+y^2)⁻¹
  have hg : Integrable g := integrable_inv_one_add_sq.const_mul _
  have hf : Integrable f := (HK ε hε τ hτ).1.norm
  have hg₀ (y : ℝ) : 0 ≤ g y := by dsimp [g]; positivity
  have hS : MeasurableSet S := (isClosed_le continuous_const continuous_abs).measurableSet
  have hBound (y : ℝ) (hy : y ∈ S) : f y ≤ g y := by
    have ha := H ε hε τ hτ |y| (hd.trans_le hy) y le_rfl
    change f y ≤ B*r^1/|y|^2 at ha
    rw [pow_one,sq_abs] at ha
    have hY : 0 < y^2 := by
      rw [←sq_abs]
      exact pow_pos (hd.trans_le hy) _
    apply ha.trans
    have hD : 0 < d^2 := sq_pos_of_pos hd
    have hYd : d^2 ≤ y^2 := by simpa only [sq_abs] using pow_le_pow_left₀ hd.le hy 2
    have hInv : (y^2)⁻¹ ≤ (d^2)⁻¹ := inv_anti₀ hD hYd
    dsimp only [g,A]
    rw [←div_eq_mul_inv]
    apply (div_le_div_iff₀ hY (by positivity)).mpr
    have hX : 1+y^2 ≤ (1+(d^2)⁻¹)*y^2 := by
      have t := mul_le_mul_of_nonneg_right hInv hY.le
      rw [inv_mul_cancel₀ hY.ne'] at t
      linarith only [t]
    nlinarith only [mul_le_mul_of_nonneg_left hX (mul_nonneg hB hr.le)]
  calc
    _ ≤ ∫ y in S,g y := setIntegral_mono_on hf.integrableOn hg.integrableOn hS hBound
    _ ≤ ∫ y,g y := setIntegral_le_integral hg (Eventually.of_forall hg₀)
    _ = _ := by dsimp only [g]; rw [integral_const_mul,integral_univ_inv_one_add_sq]; ring


end KS.Stability
