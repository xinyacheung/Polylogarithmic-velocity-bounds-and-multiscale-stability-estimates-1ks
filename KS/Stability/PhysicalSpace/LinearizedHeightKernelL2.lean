import KS.Stability.PhysicalSpace.LinearizedHeightKernelMeasure

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ENNReal

namespace KS.Stability

/-- Finite-measure Cauchy–Schwarz for actual real averages, with an
integrable square over the product. -/
theorem real_square_integral_average_bound (ν : Measure ℝ) [IsFiniteMeasure ν]
    (F : ℝ × ℝ → ℝ) (hm : Measurable F)
    (hF : Integrable (fun p => (F p)^2) ((volume : Measure ℝ).prod ν)) :
    let A := fun x => ∫ y, F (x,y) ∂ν
    Integrable (fun x => (A x)^2) volume ∧
      (∫ x, (A x)^2) ≤ ν.real univ * ∫ p, (F p)^2 ∂((volume : Measure ℝ).prod ν) := by
  dsimp only
  let A := fun x => ∫ y, F (x,y) ∂ν
  have hp : ∀ᵐ x : ℝ, (A x)^2 ≤ ν.real univ * ∫ y, (F (x,y))^2 ∂ν := by
    filter_upwards [hF.prod_right_ae] with x hx
    let q := fun y => F (x,y)
    have hq : AEStronglyMeasurable q ν :=
      (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hqlp := (memLp_two_iff_integrable_sq hq).mpr hx
    have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν)
      Real.HolderConjugate.two_two (f := fun y => |q y|) (g := fun _ => (1 : ℝ))
      (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ => zero_le_one)
      (by simpa using hqlp.norm) (by simpa using (memLp_const (μ := ν) (p := (2 : ℝ≥0∞)) (1 : ℝ)))
    have hh : (∫ y, |q y| ∂ν) ≤ Real.sqrt (∫ y, (q y)^2 ∂ν) * Real.sqrt (ν.real univ) := by
      simp only [mul_one, integral_const, smul_eq_mul, ← Real.sqrt_eq_rpow] at hCS
      simpa only [Real.rpow_two, sq_abs, one_pow, mul_one] using hCS
    have hpos : 0 ≤ ∫ y, (q y)^2 ∂ν := integral_nonneg fun _ => sq_nonneg _
    have hb := (abs_integral_le_integral_abs (μ := ν) (f := q)).trans hh
    calc
      _ = |∫ y, q y ∂ν|^2 := (sq_abs _).symm
      _ ≤ (Real.sqrt (∫ y, (q y)^2 ∂ν) * Real.sqrt (ν.real univ))^2 :=
        pow_le_pow_left₀ (abs_nonneg _) hb 2
      _ = _ := by
        rw [mul_pow, Real.sq_sqrt hpos, Real.sq_sqrt (by positivity : 0 ≤ ν.real univ)]
        ring
  have hM : Integrable (fun x => ν.real univ * ∫ y, (F (x,y))^2 ∂ν) volume :=
    hF.integral_prod_left.const_mul _
  have hA : Integrable (fun x => (A x)^2) volume := by
    apply hM.mono' (hm.aestronglyMeasurable.integral_prod_right'.pow 2)
    filter_upwards [hp] with x hx
    change ‖(A x)^2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx
  refine ⟨hA, (integral_mono_ae hA hM hp).trans_eq ?_⟩
  rw [integral_const_mul, integral_integral hF]

/-- Whole-line L² estimate for a bounded spatial kernel with compact
support in [-R,R]. The kernel may change sign, as kernel derivatives do. -/
theorem real_centered_kernel_sq_integrable (f k : ℝ → ℝ)
    (hf : Measurable f) (hk : Measurable k)
    (hf₂ : Integrable (fun x => (f x)^2) volume)
    {R B : ℝ} (hR : 0 ≤ R) (_hB : 0 ≤ B)
    (hks : ∀ x ∉ Ioc (-R) R, k x = 0)
    (hkb : ∀ x, |k x| ≤ B) :
    let A := fun x => ∫ y, k (x-y) * f y
    Integrable (fun x => (A x)^2) volume ∧
      (∫ x, (A x)^2) ≤ (2*R*B)^2 * ∫ x, (f x)^2 := by
  dsimp only
  let ν : Measure ℝ := volume.restrict (Ioc (-R) R)
  let G := fun p : ℝ × ℝ => (f (p.1-p.2))^2
  let F := fun p : ℝ × ℝ => k p.2 * f (p.1-p.2)
  have hν : ν.real univ = 2*R := by
    have h : 0 ≤ R - (-R) := by linarith
    rw [show ν.real univ = (ENNReal.ofReal (R - (-R))).toReal by simp [ν, measureReal_def, Real.volume_Ioc], ENNReal.toReal_ofReal h]
    ring
  have hGm : Measurable G := (hf.comp (measurable_fst.sub measurable_snd)).pow_const 2
  have hFm : Measurable F := (hk.comp measurable_snd).mul (hf.comp (measurable_fst.sub measurable_snd))
  have hg (r : ℝ) : MeasurePreserving (fun x : ℝ => x-r) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-r)
  have he (r : ℝ) : MeasurableEmbedding (fun x : ℝ => x-r) := by
    rw [show (fun x : ℝ => x-r) = (MeasurableEquiv.addRight (-r) : ℝ ≃ᵐ ℝ) from
      funext fun x => sub_eq_add_neg x r]
    exact (MeasurableEquiv.addRight (-r)).measurableEmbedding
  have hGtrace (r : ℝ) : (∫ x, G (x,r)) = ∫ x, (f x)^2 :=
    (hg r).integral_comp (he r) (fun x => (f x)^2)
  have hG : Integrable G ((volume : Measure ℝ).prod ν) := by
    apply (integrable_prod_iff' hGm.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun y => (hg y).integrable_comp_of_integrable hf₂, ?_⟩
    have hh : (fun r => ∫ x, ‖G (x,r)‖) = fun _ : ℝ => ∫ x, (f x)^2 := by
      funext r
      refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans (hGtrace r)
      exact Real.norm_of_nonneg (sq_nonneg (f (x-r)))
    rw [hh]
    exact integrable_const _
  have hb (p : ℝ × ℝ) : (F p)^2 ≤ B^2 * G p := by
    dsimp only [F,G]
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [← sq_abs (k p.2)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hkb _) 2
  have hF : Integrable (fun p => (F p)^2) ((volume : Measure ℝ).prod ν) := by
    apply (hG.const_mul (B^2)).mono' (hFm.pow_const 2).aestronglyMeasurable
    filter_upwards with p
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hb p
  have hav := real_square_integral_average_bound ν F hFm hF
  let A := fun x => ∫ y, k (x-y) * f y
  let A' := fun x => ∫ y, F (x,y) ∂ν
  have hAA : A = A' := by
    funext x
    have hm := Measure.measurePreserving_sub_left (volume : Measure ℝ) x
    have he := (MeasurableEquiv.subLeft x).measurableEmbedding
    have hcomp := hm.integral_comp he (fun r => k r * f (x-r))
    change (∫ r, k (x-r) * f (x-(x-r))) = ∫ r, k r * f (x-r) at hcomp
    simp only [sub_sub_cancel] at hcomp
    refine hcomp.trans ?_
    apply (setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => ?_)).symm
    rw [hks y hy, zero_mul]
  change Integrable (fun x => (A x)^2) volume ∧ (∫ x, (A x)^2) ≤ (2*R*B)^2 * ∫ x, (f x)^2
  rw [hAA]
  refine ⟨hav.1, hav.2.trans ?_⟩
  have hGi : (∫ p, G p ∂((volume : Measure ℝ).prod ν)) = (2*R) * ∫ x, (f x)^2 := by
    rw [integral_prod_symm _ hG]
    simp_rw [hGtrace]
    rw [integral_const, smul_eq_mul, hν]
  have hmono := integral_mono hF (hG.const_mul (B^2)) hb
  rw [integral_const_mul, hGi] at hmono
  rw [hν]
  exact (mul_le_mul_of_nonneg_left hmono (by positivity)).trans_eq (by ring)


end KS.Stability
