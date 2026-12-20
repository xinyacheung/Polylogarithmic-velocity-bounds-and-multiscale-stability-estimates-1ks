import KS.Stability.Estimates.NaturalQuarticDilation
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.Deriv.Pow

open MeasureTheory
open scoped FourierTransform

namespace KS.Stability

/-- Only three kernel orders are needed for the staggered smoothing
argument. After frequency dilation their first two frequency
derivatives admit a common integrable, parameter-independent Gaussian
majorant. -/
theorem naturalQuartic_frequency_jet_majorant (j : ℕ) (hj : j ≤ 2)
    (b : ℝ) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) :
    let g := naturalQuarticAngularMultiplier j b
    ContDiff ℝ 2 g ∧
      ∀ n ≤ 2, ∀ x : ℝ,
        ‖iteratedDeriv n g x‖ ≤ 100*(1+|x|)^8*Real.exp 1*Real.exp (-(x^2)) := by
  dsimp only
  let g := naturalQuarticAngularMultiplier j b
  let p := fun x : ℝ => x^j
  let p₁ := fun x : ℝ => (j : ℝ)*x^(j-1)
  let p₂ := fun x : ℝ => (j : ℝ)*(j-1 : ℕ)*x^(j-1-1)
  let A := fun x : ℝ => -(x^4)+b*x^2
  let A₁ := fun x : ℝ => -(4*x^3)+2*b*x
  let A₂ := fun x : ℝ => -(12*x^2)+2*b
  let F₀ := fun x => p x*Real.exp (A x)
  let F₁ := fun x => (p₁ x+p x*A₁ x)*Real.exp (A x)
  let F₂ := fun x => (p₂ x+2*p₁ x*A₁ x+p x*(A₁ x)^2+p x*A₂ x)*Real.exp (A x)
  let G := fun (F : ℝ → ℝ) x => Complex.I^j*(F x : ℂ)
  have eg : g = G F₀ := by
    funext x
    dsimp [g,G,F₀,naturalQuarticAngularMultiplier,p,A]
    push_cast
    rw [mul_pow]
    ring
  have hc : ContDiff ℝ 2 g := by
    rw [eg]
    have hF : ContDiff ℝ 2 F₀ := by
      dsimp only [F₀,p,A]
      fun_prop
    exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hF)
  have hp (x : ℝ) : HasDerivAt p (p₁ x) x := hasDerivAt_pow j x
  have hp₁ (x : ℝ) : HasDerivAt p₁ (p₂ x) x := by
    simpa only [p₁,p₂,mul_assoc] using (hasDerivAt_pow (j-1) x).const_mul (j : ℝ)
  have hA (x : ℝ) : HasDerivAt A (A₁ x) x := by
    have H := ((hasDerivAt_pow 4 x).neg).fun_add ((hasDerivAt_pow 2 x).const_mul b)
    convert H using 1
    dsimp only [A₁]
    push_cast
    ring
  have hA₁ (x : ℝ) : HasDerivAt A₁ (A₂ x) x := by
    have H := (((hasDerivAt_pow 3 x).const_mul (-4))).fun_add ((hasDerivAt_id x).const_mul (2*b))
    convert H using 1
    · funext y
      dsimp only [A₁,id]
      ring
    · dsimp only [A₂]
      push_cast
      ring
  have hF₀ (x : ℝ) : HasDerivAt F₀ (F₁ x) x := by
    convert (hp x).fun_mul (hA x).exp using 1
    dsimp only [F₁]
    ring
  have hF₁ (x : ℝ) : HasDerivAt F₁ (F₂ x) x := by
    convert ((hp₁ x).fun_add ((hp x).fun_mul (hA₁ x))).fun_mul (hA x).exp using 1
    dsimp only [F₂]
    ring
  have e₁ : deriv g = G F₁ := by
    rw [eg]
    funext x
    exact ((hF₀ x).ofReal_comp.const_mul (Complex.I^j)).deriv
  have e₂ : deriv (deriv g) = G F₂ := by
    rw [e₁]
    funext x
    exact ((hF₁ x).ofReal_comp.const_mul (Complex.I^j)).deriv
  have hN (F : ℝ → ℝ) (x : ℝ) : ‖G F x‖ = |F x| := by
    simp [G,Real.norm_eq_abs]
  refine ⟨hc,?_⟩
  intro n hn x
  let S := 1+|x|
  have hS : 1 ≤ S := le_add_of_nonneg_right (abs_nonneg _)
  have hs₀ : 0 ≤ S := zero_le_one.trans hS
  have hxs : |x| ≤ S := le_add_of_nonneg_left (zero_le_one)
  have hp₀ : |p x| ≤ S^2 := by
    dsimp only [p]
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hxs j).trans (pow_le_pow_right₀ hS hj)
  have hp₁' : |p₁ x| ≤ 2*S := by
    dsimp only [p₁]
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (j : ℝ)),abs_pow]
    have hJ : (j : ℝ) ≤ 2 := by exact_mod_cast hj
    have H := (pow_le_pow_left₀ (abs_nonneg _) hxs (j-1)).trans
      (pow_le_pow_right₀ hS (show j-1 ≤ 1 by omega))
    exact mul_le_mul hJ (by simpa only [pow_one] using H) (by positivity) (by norm_num)
  have hp₂' : |p₂ x| ≤ 2 := by
    dsimp only [p₂]
    interval_cases j <;> norm_num
  have hA₁' : |A₁ x| ≤ 6*S^3 := by
    have H₃ : |x^3| ≤ S^3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hxs _
    have Hx : |x| ≤ S^3 := hxs.trans (by simpa only [pow_one] using pow_le_pow_right₀ hS (show 1 ≤ 3 by decide))
    apply (abs_add_le _ _).trans
    simp only [abs_neg,abs_mul,abs_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num),
      abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),abs_of_nonneg hb₀]
    nlinarith only [H₃,mul_le_mul hb₁ Hx (abs_nonneg _) zero_le_one]
  have hA₂' : |A₂ x| ≤ 14*S^2 := by
    have H₂ : x^2 ≤ S^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hxs 2
    have HS : 1 ≤ S^2 := one_le_pow₀ hS
    apply (abs_add_le _ _).trans
    simp only [abs_neg,abs_mul,abs_of_nonneg (show (0 : ℝ) ≤ 12 by norm_num),
      abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),abs_of_nonneg hb₀,abs_of_nonneg (sq_nonneg x)]
    linarith only [H₂,HS,hb₁]
  have hE : Real.exp (A x) ≤ Real.exp 1*Real.exp (-(x^2)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp only [A]
    nlinarith only [sq_nonneg (x^2-1),mul_nonneg (sub_nonneg.mpr hb₁) (sq_nonneg x)]
  have hsPow (m : ℕ) (hm : m ≤ 8) : S^m ≤ S^8 := pow_le_pow_right₀ hS hm
  have hf₀ : |F₀ x| ≤ 100*S^8*Real.exp 1*Real.exp (-(x^2)) := by
    have H : |p x| ≤ 100*S^8 := (hp₀.trans (hsPow 2 (by decide))).trans
      (by nlinarith only [pow_nonneg hs₀ 8])
    dsimp only [F₀]
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul H hE
      (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
  have hf₁ : |F₁ x| ≤ 100*S^8*Real.exp 1*Real.exp (-(x^2)) := by
    have H : |p₁ x+p x*A₁ x| ≤ 100*S^8 := by
      have h := add_le_add hp₁'
        (mul_le_mul hp₀ hA₁' (abs_nonneg _) (by positivity))
      have hS' : S ≤ S^8 := by simpa only [pow_one] using hsPow 1 (by decide)
      calc
        _ ≤ |p₁ x|+|p x*A₁ x| := abs_add_le _ _
        _ ≤ 2*S+S^2*(6*S^3) := by simpa only [abs_mul] using h
        _ ≤ 100*S^8 := by nlinarith only [hS',hsPow 5 (by decide),pow_nonneg hs₀ 8]
    dsimp only [F₁]
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul H hE (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
  have hf₂ : |F₂ x| ≤ 100*S^8*Real.exp 1*Real.exp (-(x^2)) := by
    have H : |p₂ x+2*p₁ x*A₁ x+p x*(A₁ x)^2+p x*A₂ x| ≤ 100*S^8 := by
      have hp10 := mul_le_mul (mul_le_mul_of_nonneg_left hp₁' (by norm_num : (0 : ℝ) ≤ 2))
        hA₁' (abs_nonneg _) (by positivity)
      have hsq : (A₁ x)^2 ≤ (6*S^3)^2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hA₁' 2
      have hp20 := mul_le_mul hp₀ hsq (sq_nonneg _) (pow_nonneg hs₀ _)
      have hp30 := mul_le_mul hp₀ hA₂' (abs_nonneg _) (pow_nonneg hs₀ _)
      have hs := (abs_add_le (p₂ x+2*p₁ x*A₁ x) (p x*(A₁ x)^2)).trans
        (add_le_add (abs_add_le (p₂ x) (2*p₁ x*A₁ x)) le_rfl)
      simp only [abs_mul,abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),
        abs_of_nonneg (sq_nonneg (A₁ x))] at hs
      have h := hs.trans (add_le_add (add_le_add hp₂' hp10) hp20)
      calc
        _ ≤ |p₂ x+2*p₁ x*A₁ x+p x*(A₁ x)^2|+|p x*A₂ x| := abs_add_le _ _
        _ ≤ 2+2*(2*S)*(6*S^3)+S^2*(6*S^3)^2+S^2*(14*S^2) := by
          simpa only [abs_mul] using add_le_add h hp30
        _ ≤ 100*S^8 := by nlinarith only [one_le_pow₀ hS (n := 8),hsPow 4 (by decide),pow_nonneg hs₀ 8]
    dsimp only [F₂]
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul H hE (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
  change ‖iteratedDeriv n g x‖ ≤ 100*S^8*Real.exp 1*Real.exp (-(x^2))
  interval_cases n
  · rw [iteratedDeriv_zero,eg,hN]; exact hf₀
  · rw [iteratedDeriv_one,e₁,hN]; exact hf₁
  · rw [show (2 : ℕ) = 1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one,e₂,hN]
    exact hf₂


end KS.Stability
