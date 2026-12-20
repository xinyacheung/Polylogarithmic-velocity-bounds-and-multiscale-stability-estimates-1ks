import KS.Stability.Estimates.NaturalQuarticDilation
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open MeasureTheory Polynomial Set
open scoped FourierTransform

namespace KS.Stability

/-- The bivariate polynomial multiplier of the differentiated
quartic exponential. The inner variable is the lower-order coefficient. -/
private noncomputable def quarticExponentPolynomial : Polynomial (Polynomial ℝ) :=
  -Polynomial.X^4 + Polynomial.C (Polynomial.X : Polynomial ℝ)*Polynomial.X^2

private noncomputable def quarticJetPolynomial (j : ℕ) : ℕ → Polynomial (Polynomial ℝ)
  | 0 => Polynomial.X^j
  | n+1 =>
      (quarticJetPolynomial j n).derivative +
        quarticJetPolynomial j n * quarticExponentPolynomial.derivative

private theorem polynomial_binomial_parameter_bound (P : Polynomial (Polynomial ℝ)) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ b ∈ Icc (0 : ℝ) 1, ∀ x : ℝ,
      |(P.map (Polynomial.evalRingHom b)).eval x| ≤ C*(1+|x|)^N := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
      obtain ⟨Cp,Np,hCp,hp⟩ := hp
      obtain ⟨Cq,Nq,hCq,hq⟩ := hq
      refine ⟨Cp+Cq,max Np Nq,by positivity,?_⟩
      intro b hb x
      have hB : 1 ≤ 1+|x| := by linarith [abs_nonneg x]
      rw [Polynomial.map_add,Polynomial.eval_add]
      exact (abs_add_le _ _).trans (calc
        _ ≤ Cp*(1+|x|)^Np+Cq*(1+|x|)^Nq := add_le_add (hp b hb x) (hq b hb x)
        _ ≤ Cp*(1+|x|)^(max Np Nq)+Cq*(1+|x|)^(max Np Nq) :=
          add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (le_max_left _ _)) hCp)
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (le_max_right _ _)) hCq)
        _ = _ := by ring)
  | monomial n c =>
      have hc : Continuous (fun b : ℝ => |c.eval b|) := c.continuous.abs
      obtain ⟨B,hB⟩ := (isCompact_Icc.image hc).bddAbove
      refine ⟨max 0 B,n,le_max_left _ _,?_⟩
      intro b hb x
      simp only [Polynomial.map_monomial,Polynomial.eval_monomial,abs_mul,abs_pow]
      exact mul_le_mul ((hB (mem_image_of_mem _ hb)).trans (le_max_right _ _))
        (pow_le_pow_left₀ (abs_nonneg x) (by linarith) n) (by positivity) (le_max_left _ _)

private theorem quarticJetPolynomial_formula (j n : ℕ) (b : ℝ) :
    iteratedDeriv n (naturalQuarticAngularMultiplier j b) = fun x =>
      Complex.I^j*((((quarticJetPolynomial j n).map (Polynomial.evalRingHom b)).eval x) *
        Real.exp (((quarticExponentPolynomial.map (Polynomial.evalRingHom b)).eval x)) : ℝ) := by
  let evalB := Polynomial.evalRingHom b
  let Q := quarticExponentPolynomial.map evalB
  have hQ (x : ℝ) : Q.eval x = -(x^4)+b*x^2 := by
    simp [Q, evalB, quarticExponentPolynomial]
  induction n with
  | zero =>
      funext x
      simp only [iteratedDeriv_zero,quarticJetPolynomial,Polynomial.map_X,Polynomial.map_pow,
        Polynomial.eval_pow,Polynomial.eval_X,naturalQuarticAngularMultiplier]
      rw [show (quarticExponentPolynomial.map (Polynomial.evalRingHom b)).eval x = -(x^4)+b*x^2 from hQ x,
        Complex.ofReal_mul,Complex.ofReal_pow,mul_pow]
      ring
  | succ n ih =>
      rw [iteratedDeriv_succ,ih]
      funext x
      let P := (quarticJetPolynomial j n).map evalB
      have h := (((P.hasDerivAt x).fun_mul (Q.hasDerivAt x).exp).ofReal_comp.const_mul (Complex.I^j)).deriv
      change deriv (fun y => Complex.I^j*((P.eval y * Real.exp (Q.eval y) : ℝ) : ℂ)) x = _ at h
      change deriv (fun y => Complex.I^j*((P.eval y * Real.exp (Q.eval y) : ℝ) : ℂ)) x = _
      rw [h]
      have hp (A : Polynomial (Polynomial ℝ)) :
          (A.derivative.map evalB).eval x = (A.map evalB).derivative.eval x :=
        congrArg (fun F : Polynomial ℝ => F.eval x) (Polynomial.derivative_map A evalB).symm
      change _ = Complex.I^j*(((quarticJetPolynomial j (n+1)).map evalB).eval x * Real.exp (Q.eval x) : ℝ)
      simp only [quarticJetPolynomial,Polynomial.map_add,Polynomial.map_mul,Polynomial.eval_add,
        Polynomial.eval_mul,hp]
      dsimp only [P,Q]
      push_cast
      ring

private theorem integrable_abs_polynomial_gaussian (N : ℕ) :
    Integrable (fun x : ℝ => (1+|x|)^N*Real.exp (-(x^2))) := by
  have h₀ : Integrable (fun x : ℝ => Real.exp (-(x^2))) := by
    simpa only [neg_mul,one_mul] using integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
  have hN' : Integrable (fun x : ℝ => x^N*Real.exp (-(x^2))) := by
    simpa only [neg_mul,one_mul,Real.rpow_natCast] using
      integrable_rpow_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
        (show (-1 : ℝ) < (↑N : ℝ) from (by norm_num : (-1 : ℝ) < 0).trans_le (Nat.cast_nonneg N))
  have hN : Integrable (fun x : ℝ => |x|^N*Real.exp (-(x^2))) := by
    simpa only [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (Real.exp_pos _)] using hN'.norm
  apply ((h₀.add hN).const_mul ((2 : ℝ)^N)).mono'
  · exact (by fun_prop : Continuous (fun x : ℝ => (1+|x|)^N*Real.exp (-(x^2)))).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_of_nonneg (by positivity)]
    change (1+|x|)^N*Real.exp (-(x^2)) ≤
      (2 : ℝ)^N*(Real.exp (-(x^2))+|x|^N*Real.exp (-(x^2)))
    have hB : (1+|x|)^N ≤ (2 : ℝ)^N*(1+|x|^N) := by
      rcases le_total |x| 1 with h|h
      · exact (pow_le_pow_left₀ (by positivity) (show 1+|x| ≤ 2 by linarith) N).trans
          (le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (abs_nonneg x) N]))
      · calc
          _ ≤ (2*|x|)^N := pow_le_pow_left₀ (by positivity) (by linarith) N
          _ = 2^N*|x|^N := mul_pow _ _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc
      _ ≤ (2 : ℝ)^N*(1+|x|^N)*Real.exp (-(x^2)) :=
        mul_le_mul_of_nonneg_right hB (by positivity)
      _ = _ := by ring

/-- Uniform frequency-derivative L¹ bounds at any fixed order. They are
for the actual normalized multiplier, uniformly over the allowed
second-order coefficient. -/
theorem naturalQuartic_frequency_all_orders_L1 (j n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ Icc (0 : ℝ) 1,
      Integrable (iteratedDeriv n (naturalQuarticAngularMultiplier j b)) ∧
        (∫ x, ‖iteratedDeriv n (naturalQuarticAngularMultiplier j b) x‖) ≤ C := by
  obtain ⟨C,N,hC,hP⟩ := polynomial_binomial_parameter_bound (quarticJetPolynomial j n)
  let d := fun x : ℝ => (C*Real.exp 1)*((1+|x|)^N*Real.exp (-(x^2)))
  have hd : Integrable d := (integrable_abs_polynomial_gaussian N).const_mul _
  have hd₀ (x : ℝ) : 0 ≤ d x := by dsimp [d]; positivity
  refine ⟨∫ x,d x,integral_nonneg hd₀,?_⟩
  intro b hb
  let g := naturalQuarticAngularMultiplier j b
  have hB (x : ℝ) : ‖iteratedDeriv n g x‖ ≤ d x := by
    rw [quarticJetPolynomial_formula]
    dsimp only
    rw [norm_mul,norm_pow,Complex.norm_I,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (Real.exp_pos _).le]
    have hQ : (quarticExponentPolynomial.map (Polynomial.evalRingHom b)).eval x =
        -(x^4)+b*x^2 := by simp [quarticExponentPolynomial]
    rw [hQ]
    have hE : Real.exp (-(x^4)+b*x^2) ≤ Real.exp 1*Real.exp (-(x^2)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr
        (by nlinarith only [sq_nonneg (x^2-1),mul_nonneg (sub_nonneg.mpr hb.2) (sq_nonneg x)])
    exact (mul_le_mul (hP b hb x) hE (by positivity) (by positivity)).trans_eq (by dsimp [d]; ring)
  have hc : Continuous (iteratedDeriv n g) := by
    rw [quarticJetPolynomial_formula]
    exact continuous_const.mul (Complex.continuous_ofReal.comp
      (((_ : Polynomial ℝ)).continuous.mul (Real.continuous_exp.comp ((_ : Polynomial ℝ)).continuous)))
  have hI : Integrable (iteratedDeriv n g) :=
    hd.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall hB)
  exact ⟨hI,integral_mono hI.norm hd hB⟩


end KS.Stability
