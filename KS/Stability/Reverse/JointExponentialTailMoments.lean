import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace KS.Stability

/-- Polynomial moments of exponentially decaying reference coefficients beyond a core H
have a uniform exponentially small bound, including the affine trace modes. -/
theorem reverse_joint_exponential_tail_moments {κ : ℝ} (hk : 0<κ) (p : ℕ) :
    ∃ B : ℝ,0≤B ∧ ∀ H : ℝ,
      let T := {x : ℝ | H≤|x|}
      Integrable (fun x : ℝ => |x|^p*Real.exp (-κ*|x|)) ∧
      (∫ x in T,|x|^p*Real.exp (-κ*|x|)) ≤ B*Real.exp (-(κ/2)*H) := by
  let f := fun y : ℝ => |y|^p*Real.exp (-(κ/2)*|y|)
  have cf : Continuous f := (continuous_abs.pow p).mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))
  have pf (y : ℝ) : 0≤f y := mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le
  have pos : IntegrableOn f (Ioi 0) := by
    have T := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=(p:ℝ)) (b:=κ/2)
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
  refine ⟨∫ x,f x,integral_nonneg pf,?_⟩
  intro H T
  have cmp (x : ℝ) : |x|^p*Real.exp (-κ*|x|)≤f x := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg (abs_nonneg _) p)
    nlinarith only [mul_nonneg hk.le (abs_nonneg x)]
  have g : Integrable (fun x : ℝ => |x|^p*Real.exp (-κ*|x|)) :=
    int.mono' (((continuous_abs.pow p).mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).aestronglyMeasurable) (ae_of_all _ (fun x => by
      change ‖|x|^p*Real.exp (-κ*|x|)‖≤f x
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) p) (Real.exp_pos _).le)]; exact cmp x))
  refine ⟨g,?_⟩
  have mt : MeasurableSet T := measurableSet_le measurable_const continuous_abs.measurable
  have M := setIntegral_mono_on (s:=T) g.integrableOn (int.integrableOn.mul_const (Real.exp (-(κ/2)*H))) mt (fun x hx => ?_)
  · change (∫ x in T,|x|^p*Real.exp (-κ*|x|))≤∫ x in T,f x*Real.exp (-(κ/2)*H) at M
    rw [integral_mul_const] at M
    exact M.trans (mul_le_mul_of_nonneg_right (setIntegral_le_integral int (ae_of_all _ pf)) (Real.exp_pos _).le)
  · change |x|^p*Real.exp (-κ*|x|)≤(|x|^p*Real.exp (-(κ/2)*|x|))*Real.exp (-(κ/2)*H)
    rw [mul_assoc,←Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg (abs_nonneg _) p)
    change H≤|x| at hx
    nlinarith only [mul_le_mul_of_nonneg_left hx hk.le]
end KS.Stability
