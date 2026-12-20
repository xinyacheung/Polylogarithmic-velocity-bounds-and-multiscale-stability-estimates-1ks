import KS.Stability.Estimates.TranslatedCompensatedPrimitive

open Set Filter MeasureTheory
open scoped NNReal ENNReal

namespace KS.Stability

/-- The window length is the only cost of the translated compensation in
L². This covers any measurable, square-integrable real input. -/
theorem translatedCompensatedPrimitive_sq_integral (d : ℝ) (hd : 0 ≤ d)
    (z : ℝ → ℝ) (hz : Measurable z) (hz₂ : Integrable (fun x => (z x)^2) volume) :
    Integrable (fun x => (translatedCompensatedPrimitive d z x)^2) volume ∧
      (∫ x, (translatedCompensatedPrimitive d z x)^2) ≤ d^2 * ∫ x, (z x)^2 := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 d)
  let G := fun p : ℝ × ℝ => (z (p.1-p.2))^2
  have hν : ν.real univ = d := by
    simp [ν, measureReal_def, Real.volume_Ioc, hd]
  have hGm : Measurable G := (hz.comp (measurable_fst.sub measurable_snd)).pow_const 2
  have hzm : Measurable (fun p : ℝ × ℝ => z (p.1-p.2)) :=
    hz.comp (measurable_fst.sub measurable_snd)
  have hg (r : ℝ) : MeasurePreserving (fun x : ℝ => x - r) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-r)
  have he (r : ℝ) : MeasurableEmbedding (fun x : ℝ => x - r) := by
    rw [show (fun x : ℝ => x - r) = (MeasurableEquiv.addRight (-r) : ℝ ≃ᵐ ℝ) from
      funext fun x => sub_eq_add_neg x r]
    exact (MeasurableEquiv.addRight (-r)).measurableEmbedding
  have hGint (r : ℝ) : Integrable (fun x => G (x,r)) volume :=
    (hg r).integrable_comp_of_integrable hz₂
  have hGtrace (r : ℝ) : (∫ x, G (x,r)) = ∫ x, (z x)^2 :=
    (hg r).integral_comp (he r) (fun x => (z x)^2)
  have hG : Integrable G ((volume : Measure ℝ).prod ν) := by
    apply (integrable_prod_iff' hGm.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall hGint, ?_⟩
    have hh : (fun r => ∫ x, ‖G (x,r)‖) = fun _ : ℝ => ∫ x, (z x)^2 := by
      funext r
      refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans (hGtrace r)
      exact Real.norm_of_nonneg (sq_nonneg (z (x-r)))
    rw [hh]
    exact integrable_const _
  have htranslate (x : ℝ) : translatedCompensatedPrimitive d z x = ∫ r, z (x-r) ∂ν := by
    have h := (intervalIntegral.integral_comp_sub_left z (a := 0) (b := d) x)
    rw [sub_zero, intervalIntegral.integral_of_le hd] at h
    exact h.symm
  have hpoint : ∀ᵐ x : ℝ, (translatedCompensatedPrimitive d z x)^2 ≤ d * ∫ r, G (x,r) ∂ν := by
    filter_upwards [hG.prod_right_ae] with x hx
    let q := fun r : ℝ => z (x-r)
    have hq : AEStronglyMeasurable q ν :=
      (hzm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hqLp := (memLp_two_iff_integrable_sq hq).mpr hx
    have habs : MemLp (fun r => |q r|) (2 : ℝ≥0∞) ν := hqLp.norm
    have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν)
      Real.HolderConjugate.two_two (f := fun r => |q r|) (g := fun _ => (1 : ℝ))
      (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ => zero_le_one)
      (by simpa using habs) (by simpa using (memLp_const (μ := ν) (p := (2 : ℝ≥0∞)) (1 : ℝ)))
    have hh : (∫ r, |q r| ∂ν) ≤ Real.sqrt (∫ r, (q r)^2 ∂ν) * Real.sqrt d := by
      simp only [mul_one, integral_const, smul_eq_mul, hν, ← Real.sqrt_eq_rpow] at hCS
      simpa only [Real.rpow_two, sq_abs, one_pow, mul_one] using hCS
    rw [htranslate]
    have hqPos : 0 ≤ ∫ r, (q r)^2 ∂ν := integral_nonneg fun _ => sq_nonneg _
    have hb := (abs_integral_le_integral_abs (μ := ν) (f := q)).trans hh
    calc
      _ = |∫ r, q r ∂ν|^2 := (sq_abs _).symm
      _ ≤ (Real.sqrt (∫ r, (q r)^2 ∂ν) * Real.sqrt d)^2 :=
        pow_le_pow_left₀ (abs_nonneg _) hb 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hqPos, Real.sq_sqrt hd]; ring
  have hM : Integrable (fun x => d * ∫ r, G (x,r) ∂ν) volume := hG.integral_prod_left.const_mul d
  have hP : Integrable (fun x => (translatedCompensatedPrimitive d z x)^2) volume := by
    have hm : AEStronglyMeasurable (translatedCompensatedPrimitive d z) volume := by
      rw [funext htranslate]
      exact hzm.aestronglyMeasurable.integral_prod_right'
    apply hM.mono' (hm.pow 2)
    filter_upwards [hpoint] with x hx
    change ‖(translatedCompensatedPrimitive d z x)^2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx
  refine ⟨hP, (integral_mono_ae hP hM hpoint).trans_eq ?_⟩
  rw [integral_const_mul, integral_integral hG, integral_prod_symm _ hG]
  simp_rw [hGtrace]
  rw [integral_const, smul_eq_mul, hν]
  ring


end KS.Stability
