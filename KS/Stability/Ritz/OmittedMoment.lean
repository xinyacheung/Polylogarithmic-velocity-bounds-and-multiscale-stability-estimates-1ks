import KS.Stability.Ritz.DecayingMoments
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
open MeasureTheory Set Real Filter
namespace KS.Stability
/-- Each true omitted mode has an absolute measured moment; the exact
Gamma factor retains the decay of the first omitted layer. -/
theorem shock_ritz_omitted_moment (A:ℝ→ℝ) (am:Measurable A) {e d:ℝ} (_ep:0≤e) (dp:0<d)
    (bound:∀ x>0,|A x|≤e*Real.exp (-d*x)) (j:ℕ) :
    IntegrableOn (fun x=>|A x| *x^j) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ),|A x| *x^j)≤e*((j.factorial:ℝ)/d^(j+1)):=by
  let F:=fun x:ℝ=>x^j*Real.exp (-d*x)
  have Im:=integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=(j:ℝ)) (b:=d)
    (lt_of_lt_of_le (by norm_num : (-1:ℝ)<0) (Nat.cast_nonneg j)) (by norm_num) dp
  have I : IntegrableOn F (Ioi 0):=by simpa only [Real.rpow_natCast,Real.rpow_one,F] using Im
  have eval :=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=((j+1:ℕ):ℝ)) (by positivity) dp
  have T : (∫ x in Ioi (0:ℝ),F x)=(j.factorial:ℝ)/d^(j+1):=by
    have exp1 : ((j+1:ℕ):ℝ)-1=(j:ℝ):=by push_cast;ring
    rw [exp1] at eval
    simp only [Real.rpow_natCast] at eval
    rw [Nat.cast_add_one,Real.Gamma_nat_eq_factorial] at eval
    simpa only [F,←neg_mul,one_div,inv_pow,div_eq_mul_inv,mul_one,one_mul,mul_comm (d^(j+1))⁻¹ (j.factorial:ℝ)] using eval
  have good : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)),0<x:=ae_restrict_mem measurableSet_Ioi
  have point : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)),|A x| *x^j≤e*F x:=by
    filter_upwards [good] with x hx;exact (mul_le_mul_of_nonneg_right (bound x hx) (pow_nonneg hx.le j)).trans_eq (by dsimp only [F];ring)
  have int : IntegrableOn (fun x=>|A x| *x^j) (Ioi 0):=by
    apply (I.const_mul e).mono' ((continuous_abs.measurable.comp am).mul (measurable_id.pow_const j)).aestronglyMeasurable
    filter_upwards [point,good] with x h hx
    change ‖|A x| *x^j‖≤e*F x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hx.le j))];exact h
  refine ⟨int, (integral_mono_ae int (I.const_mul e) point).trans_eq ?_⟩
  rw [integral_const_mul,T]
end KS.Stability
