import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open Set MeasureTheory Real Filter
namespace KS.Stability
/-- The measured exponential tail of a real lower coefficient supplies
both absolute one-dimensional moments required by the half-line form. -/
theorem shock_ritz_decaying_moments (A : ℝ→ℝ) (am : Measurable A) {B : ℝ} (_bp : 0≤B)
    (tail : ∀ x>0,|A x|≤B*Real.exp (-(1/3:ℝ)*x)) :
    IntegrableOn (fun x=>|A x| *(1+x)^3) (Ioi 0) ∧ IntegrableOn (fun x=>|A x| *(1+x)) (Ioi 0) := by
  let δ:=fun x : ℝ=>Real.exp (-(1/3:ℝ)*x)
  have moments (j : ℕ) : IntegrableOn (fun x:ℝ=>x^j*δ x) (Ioi 0):=by
    have H:=integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=(j:ℝ)) (b:=1/3) (lt_of_lt_of_le (by norm_num : (-1:ℝ)<0) (Nat.cast_nonneg j)) (by norm_num) (by norm_num)
    simpa only [Real.rpow_natCast,Real.rpow_one,δ] using H
  have i0 : IntegrableOn δ (Ioi 0):=by simpa only [pow_zero,one_mul] using moments 0
  have total : IntegrableOn (fun x=>(1+x)^3*δ x) (Ioi 0):=by
    have I:=(i0.add ((moments 1).const_mul 3)).add (((moments 2).const_mul 3).add (moments 3))
    exact I.congr_fun (fun x _=>by dsimp only [Pi.add_apply,Pi.mul_apply];ring) measurableSet_Ioi
  have one : IntegrableOn (fun x=>(1+x)*δ x) (Ioi 0):=by
    have I:=i0.add (moments 1)
    exact I.congr_fun (fun x _=>by dsimp only [Pi.add_apply];ring) measurableSet_Ioi
  have bound (j : ℕ) (I : IntegrableOn (fun x=>(1+x)^j*δ x) (Ioi 0)) :
      IntegrableOn (fun x=>|A x| *(1+x)^j) (Ioi 0):=by
    apply (I.const_mul B).mono' ((continuous_abs.measurable.comp am).mul ((measurable_const.add measurable_id).pow_const j)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with x hx
    change ‖|A x| *(1+x)^j‖≤B*((1+x)^j*δ x)
    have pos : 0≤(1+x)^j:=pow_nonneg (by linarith only [show 0<x from hx]) _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) pos)]
    exact (mul_le_mul_of_nonneg_right (tail x hx) pos).trans_eq (by dsimp only [δ];ring)
  exact ⟨bound 3 total,by simpa only [pow_one] using bound 1 (by simpa only [pow_one] using one)⟩
end KS.Stability
