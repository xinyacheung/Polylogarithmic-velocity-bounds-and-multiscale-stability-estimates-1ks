import KS.Stability.Estimates.ConservativeOperatorRestart
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open Set MeasureTheory
open scoped NNReal
namespace KS.Stability

theorem damped_volterra_kernel (rate t : ℝ) (hrate : 0 < rate) (_ht : 0 ≤ t) :
    Real.exp (-rate*t)*(∫ s in (0:ℝ)..t,Real.exp (rate*s)) ≤ rate⁻¹ := by
  let G := fun s : ℝ => Real.exp (rate*s)/rate
  have H (s : ℝ) : HasDerivAt G (Real.exp (rate*s)) s := by
    have d := ((((hasDerivAt_id s).const_mul rate).exp).div_const rate)
    convert d using 1 <;> simp [G,hrate.ne']
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := t) (fun s _ => H s)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable (μ := volume) 0 t)
  rw [hi]; dsimp only [G]; rw [mul_zero,Real.exp_zero,neg_mul,Real.exp_neg]
  have hpos := Real.exp_pos (rate*t)
  field_simp
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {T : ℝ≥0}

noncomputable def galerkinSource (A : C(TimeInterval T,E →L[ℝ] E)) (rate : ℝ)
    (v : C(TimeInterval T,E)) : C(ℝ,E) :=
  let θ := projIcc 0 T.val T.property
  ⟨fun s => Real.exp (rate*s) • A (θ s) (v (θ s)),
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      ((A.continuous.comp continuous_projIcc).clm_apply (v.continuous.comp continuous_projIcc))⟩

noncomputable def galerkinPicard (A : C(TimeInterval T,E →L[ℝ] E)) (rate : ℝ) (f : E)
    (v : C(TimeInterval T,E)) : C(TimeInterval T,E) :=
  let G := galerkinSource A rate v
  ⟨fun t => Real.exp (-rate*t.val) • (f+∫ s in (0:ℝ)..t.val,G s),
    (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul
      (continuous_const.add ((intervalIntegral.continuous_primitive
        (fun a b => G.continuous.intervalIntegrable (μ := volume) a b) 0).comp continuous_subtype_val))⟩

omit [CompleteSpace E] in
theorem galerkin_contract (A : C(TimeInterval T,E →L[ℝ] E)) (rate : ℝ) (f : E) (hrate : 0 < rate)
    (hA : ‖A‖ ≤ rate/2) : ContractingWith (1/2 : ℝ≥0) (galerkinPicard A rate f) := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
  intro v w
  rw [dist_eq_norm,dist_eq_norm]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  let V := galerkinSource A rate v
  let W := galerkinSource A rate w
  let D := ‖A‖*‖v-w‖
  have hAN : 0 ≤ ‖A‖ := ((A t).opNorm_nonneg).trans (A.norm_coe_le_norm t)
  have hD : 0 ≤ D := mul_nonneg hAN (norm_nonneg (v-w))
  have he (s : ℝ) : ‖V s-W s‖ ≤ Real.exp (rate*s)*D := by
    let r := projIcc 0 T.val T.property s
    change ‖Real.exp (rate*s) • (A r (v r))-Real.exp (rate*s) • (A r (w r))‖ ≤ _
    rw [← smul_sub,← map_sub,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (((A r).le_opNorm _).trans (mul_le_mul (A.norm_coe_le_norm r)
      ((v-w).norm_coe_le_norm r) (norm_nonneg _) hAN)) (Real.exp_pos _).le
  have ht := intervalIntegral.norm_integral_le_of_norm_le t.property.1 (.of_forall fun s _ => he s)
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const).intervalIntegrable (μ := volume) 0 t.val)
  rw [intervalIntegral.integral_mul_const] at ht
  change ‖Real.exp (-rate*t.val) • (f+∫ s in (0:ℝ)..t.val,V s)-Real.exp (-rate*t.val) • (f+∫ s in (0:ℝ)..t.val,W s)‖ ≤ _
  rw [← smul_sub,add_sub_add_left_eq_sub,← intervalIntegral.integral_sub
    (V.continuous.intervalIntegrable ..) (W.continuous.intervalIntegrable ..),norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  have H := mul_le_mul_of_nonneg_right (damped_volterra_kernel rate t.val hrate t.property.1) hD
  have H' := mul_le_mul_of_nonneg_left ht (Real.exp_pos (-rate*t.val)).le
  refine H'.trans ((mul_assoc _ _ _).symm.le.trans (H.trans ?_))
  change rate⁻¹*(‖A‖*‖v-w‖) ≤ (1/2:ℝ)*‖v-w‖
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [inv_mul_eq_div,div_le_iff₀ hrate]; linarith

end KS.Stability
