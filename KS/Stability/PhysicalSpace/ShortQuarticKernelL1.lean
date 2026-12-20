import KS.Stability.Estimates.NaturalQuarticUniformFrequencyJets
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open MeasureTheory
open scoped FourierTransform NNReal

namespace KS.Stability

/-- Uniform physical-space L¹ bounds on the normalized zero, first,
and second derivative kernels. -/
theorem naturalQuartic_normalized_kernel_L1 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ), j ≤ 2 → ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
      let K := 𝓕⁻ (naturalQuarticAngularMultiplier j b)
      Integrable K ∧ (∫ x, ‖K x‖) ≤ C := by
  let d := fun x : ℝ => 100*(1+|x|)^8*Real.exp 1*Real.exp (-(x^2))
  have hd₀ (x : ℝ) : 0 ≤ d x := by dsimp only [d]; positivity
  have H (x : ℝ) : (1+|x|)^8 ≤ 2^8*(1+x^8) := by
    rcases le_total |x| 1 with h|h
    · have h' : (1+|x|)^8 ≤ (2 : ℝ)^8 := by
        apply pow_le_pow_left₀ (by positivity)
        linarith
      exact h'.trans (by nlinarith only [pow_nonneg (sq_nonneg x) 4])
    · have h' : (1+|x|)^8 ≤ (2*|x|)^8 := by
        apply pow_le_pow_left₀ (by positivity)
        linarith
      rw [mul_pow,show |x|^8 = x^8 by
        simp only [show (8 : ℕ) = 2*4 by decide,pow_mul,sq_abs]] at h'
      exact h'.trans (by nlinarith only [pow_nonneg (sq_nonneg x) 4])
  have hg₀ : Integrable (fun x : ℝ => Real.exp (-(x^2))) := by
    simpa only [neg_mul,one_mul] using integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
  have hg₈ : Integrable (fun x : ℝ => x^8*Real.exp (-(x^2))) := by
    have H := integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
      (show (-1 : ℝ) < (↑(8 : ℕ) : ℝ) by norm_num)
    simpa only [neg_mul,one_mul,Real.rpow_natCast] using H
  have hg : Integrable (fun x : ℝ => (1+x^8)*Real.exp (-(x^2))) := by
    convert hg₀.add hg₈ using 1
    funext x
    change (1+x^8)*Real.exp (-(x^2)) = Real.exp (-(x^2))+x^8*Real.exp (-(x^2))
    ring
  have hd : Integrable d := by
    apply (hg.const_mul (100*2^8*Real.exp 1)).mono'
    · have h : Continuous d := by dsimp only [d]; fun_prop
      exact h.aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro x
      rw [Real.norm_of_nonneg (hd₀ x)]
      dsimp only [d]
      nlinarith only [mul_le_mul_of_nonneg_right (H x)
        (show 0 ≤ 100*Real.exp 1*Real.exp (-(x^2)) by positivity)]
  let N := ∫ x, d x
  have hN : 0 ≤ N := integral_nonneg hd₀
  refine ⟨Real.pi*(N+(4*Real.pi^2)⁻¹*N),by positivity,?_⟩
  intro j hj b hb₀ hb₁
  dsimp only
  let g := naturalQuarticAngularMultiplier j b
  obtain ⟨hc,hbound⟩ := naturalQuartic_frequency_jet_majorant j hj b hb₀ hb₁
  have hi (n : ℕ) (hn : n ≤ 2) : Integrable (iteratedDeriv n g) :=
    hd.mono' (hc.continuous_iteratedDeriv n (by exact_mod_cast hn)).aestronglyMeasurable
      (Filter.Eventually.of_forall (hbound n hn))
  have HB (n : ℕ) (hn : n ≤ 2) : (∫ x, ‖iteratedDeriv n g x‖) ≤ N :=
    integral_mono (hi n hn).norm hd (hbound n hn)
  obtain ⟨hL,hG⟩ := inverseFourier_kernel_L1 hc hi
  refine ⟨hL,hG.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
  exact add_le_add (by simpa only [iteratedDeriv_zero] using HB 0 (by decide))
    (mul_le_mul_of_nonneg_left (HB 2 (by decide)) (by positivity))

/-- The actual W34 Fourier-convention short-time kernel has the
correct τ^(-j/4) L¹ cost for j=0,1,2. -/
theorem physical_quartic_short_kernel_L1 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ), j ≤ 2 → ∀ (τ : ℝ≥0), 0 < τ → τ ≤ 1 →
      let K := 𝓕⁻ (fun ξ => ((((2*Real.pi*ξ : ℝ) : ℂ)*Complex.I)^j * frequencyMultiplier 0 τ ξ))
      Integrable K ∧ (∫ x, ‖K x‖) ≤ C*(τ : ℝ)^(-(j : ℝ)/4) := by
  obtain ⟨C,hC,H⟩ := naturalQuartic_normalized_kernel_L1
  refine ⟨C,hC,?_⟩
  intro j hj τ hτ hτ₁
  dsimp only
  let r := (τ : ℝ)^(1/4 : ℝ)
  let a := 2*Real.pi*r
  let f := naturalQuarticAngularMultiplier j (r^2)
  let K := 𝓕⁻ (fun ξ => ((((2*Real.pi*ξ : ℝ) : ℂ)*Complex.I)^j * frequencyMultiplier 0 τ ξ))
  have hr : 0 < r := Real.rpow_pos_of_pos hτ _
  have hr₁ : r ≤ 1 := Real.rpow_le_one τ.property hτ₁ (by norm_num)
  have ha : 0 < a := by dsimp only [a]; positivity
  obtain ⟨hf,hfL⟩ := H j hj (r^2) (sq_nonneg _) (by
    simpa only [one_pow] using pow_le_pow_left₀ hr.le hr₁ 2)
  have hmult : (fun ξ => ((((2*Real.pi*ξ : ℝ) : ℂ)*Complex.I)^j * frequencyMultiplier 0 τ ξ)) =
      fun ξ => ((r⁻¹ : ℝ) : ℂ)^j*f (a*ξ) :=
    funext (physical_quartic_multiplier_normalized j τ hτ)
  have hK (x : ℝ) : K x = ((r⁻¹ : ℝ) : ℂ)^j*(a⁻¹ • 𝓕⁻ f (x/a)) := by
    dsimp only [K]
    rw [hmult]
    calc
      _ = ((r⁻¹ : ℝ) : ℂ)^j*𝓕⁻ (fun ξ => f (a*ξ)) x := by
        rw [Real.fourierInv_eq',Real.fourierInv_eq',← integral_const_mul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun _ => by simp only [smul_eq_mul]; ring
      _ = _ := by rw [inverseFourier_positive_dilation f ha]
  have hKi : Integrable K := by
    have H := (((hf.comp_mul_left' (inv_ne_zero ha.ne')).smul (a⁻¹)).const_mul (((r⁻¹ : ℝ) : ℂ)^j))
    refine H.congr ?_
    apply Filter.Eventually.of_forall
    intro x
    rw [hK]
    simp only [Pi.smul_apply,div_eq_mul_inv,mul_comm x,f]
  have eq_norm (x : ℝ) : ‖K x‖ = (r⁻¹)^j*a⁻¹*‖𝓕⁻ f (a⁻¹*x)‖ := by
    rw [hK,norm_mul,norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr),abs_of_pos (inv_pos.mpr ha),div_eq_mul_inv,mul_comm x]
    ring
  refine ⟨hKi,?_⟩
  change (∫ x, ‖K x‖) ≤ _
  simp_rw [eq_norm]
  have Hint := Measure.integral_comp_inv_mul_left (fun y => ‖𝓕⁻ f y‖) a
  rw [abs_of_pos ha,smul_eq_mul] at Hint
  rw [integral_const_mul,Hint]
  have hR : (r⁻¹)^j = (τ : ℝ)^(-(j : ℝ)/4) := by
    have Hinv : r⁻¹ = (τ : ℝ)^(-(1/4) : ℝ) := (Real.rpow_neg τ.property _).symm
    calc
      (r⁻¹)^j = ((τ : ℝ)^(-(1/4) : ℝ))^(j : ℝ) := by
        rw [Hinv,Real.rpow_natCast]
      _ = (τ : ℝ)^((-(1/4) : ℝ)*(j : ℝ)) := (Real.rpow_mul τ.property _ _).symm
      _ = _ := by congr 1; ring
  calc
    _ = (r⁻¹)^j*(∫ x, ‖𝓕⁻ f x‖) := by field_simp [ha.ne']
    _ ≤ (r⁻¹)^j*C := mul_le_mul_of_nonneg_left hfL (pow_nonneg (inv_nonneg.mpr hr.le) j)
    _ = _ := by rw [hR,mul_comm]


end KS.Stability
