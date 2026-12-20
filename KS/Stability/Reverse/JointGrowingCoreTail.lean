import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace KS.Stability

/-- Exponential template tails retain a bounded p-th absolute moment on every
growing core. A uniform matching error enters with its exact H^(p+1) price. -/
theorem reverse_joint_growing_core_tail {κ : ℝ} (hk : 0<κ) (p : ℕ) :
    ∃ B : ℝ,0≤B ∧ ∀ (H δ : ℝ),0≤H → 0≤δ →
      (∫ y in (-H)..H,|y|^p*(Real.exp (-(κ*|y|))+δ)^2)≤B+4*H^(p+1)*δ^2 := by
  let f := fun y : ℝ => |y|^p*Real.exp (-(2*κ)*|y|)
  have cf : Continuous f := (continuous_abs.pow p).mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))
  have pf (y : ℝ) : 0≤f y := mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le
  have pos : IntegrableOn f (Ioi 0) := by
    have T := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=(p:ℝ)) (b:=2*κ)
      (by linarith only [Nat.cast_nonneg (α:=ℝ) p] : (-1:ℝ)<p) zero_lt_one (by positivity)
    apply T.congr_fun _ measurableSet_Ioi
    intro x hx
    dsimp only [f]
    rw [abs_of_pos (show 0<x from hx),Real.rpow_natCast,Real.rpow_one]
  have int : Integrable f := by
    rw [←integrableOn_univ,←@Iio_union_Ici _ _ (0:ℝ),integrableOn_union,integrableOn_Ici_iff_integrableOn_Ioi]
    refine ⟨?_,pos⟩
    rw [←(Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding]
    simpa only [Function.comp_def,f,abs_neg,neg_preimage,neg_Iio,neg_zero] using pos
  refine ⟨2*(∫ y,f y),mul_nonneg (by norm_num) (integral_nonneg pf),?_⟩
  intro H δ hH _hδ
  have lr : -H≤H := by linarith
  have cnt : Continuous (fun y : ℝ => |y|^p*(Real.exp (-(κ*|y|))+δ)^2) :=
    (continuous_abs.pow p).mul (((Real.continuous_exp.comp (continuous_const.mul continuous_abs).neg).add continuous_const).pow 2)
  have ih := (cf.intervalIntegrable (μ:=volume) (-H) H).const_mul 2
  let K := 2*H^p*δ^2
  have ik : IntervalIntegrable (fun _ : ℝ => K) volume (-H) H := intervalIntegrable_const
  have mono := intervalIntegral.integral_mono_on lr (cnt.intervalIntegrable (-H) H) (ih.add ik) (fun x hx => ?_)
  · change (∫ x in (-H)..H,_)≤∫ x in (-H)..H,2*f x+K at mono
    rw [intervalIntegral.integral_add ih ik,intervalIntegral.integral_const_mul,intervalIntegral.integral_const] at mono
    have fe : (∫ x in (-H)..H,f x)≤∫ x,f x := by
      rw [intervalIntegral.integral_of_le lr]
      exact setIntegral_le_integral int (ae_of_all _ pf)
    dsimp only [K,smul_eq_mul] at mono
    rw [pow_succ]
    linarith only [mono,fe]
  · have ab := abs_le.mpr hx
    have hpow := pow_le_pow_left₀ (abs_nonneg _) ab p
    have exp₂ : (Real.exp (-(κ*|x|)))^2=Real.exp (-(2*κ)*|x|) := by
      rw [sq,←Real.exp_add]; congr 1; ring
    change |x|^p*(Real.exp (-(κ*|x|))+δ)^2≤2*f x+K
    dsimp only [f,K]
    rw [←exp₂]
    nlinarith only [mul_nonneg (pow_nonneg (abs_nonneg x) p) (sq_nonneg (Real.exp (-(κ*|x|))-δ)),
      mul_le_mul_of_nonneg_right hpow (sq_nonneg δ)]
end KS.Stability
