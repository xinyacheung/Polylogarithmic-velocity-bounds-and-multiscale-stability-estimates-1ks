import KS.Stability.PhysicalSpace.SlopeNaturalSource

open Set Filter MeasureTheory
namespace KS.Stability

/-- Absorb the product of the two quarter-order endpoint singularities
using the arithmetic mean of their squares on the actual physical interval. -/
theorem quarter_kernel_pair {t C : ℝ} (ht : 0 < t) (hC : 0 ≤ C) (G : ℝ → ℝ)
    (hi : IntervalIntegrable G volume 0 t)
    (H : ∀ r ∈ Ioo 0 t, G r ≤ C*((t-r)^(-(1/4:ℝ))*r^(-(1/4:ℝ)))) :
    (∫ r in (0:ℝ)..t,G r) ≤ 2*C*t^(1/2:ℝ) := by
  let f := fun r : ℝ => r^(-(1/2:ℝ))
  have hf : IntervalIntegrable f volume 0 t := intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hg : IntervalIntegrable (fun r => f (t-r)) volume 0 t := by
    simpa only [sub_self,sub_zero] using (hf.comp_sub_left t).symm
  have he : (∫ r in (0:ℝ)..t,f r) = 2*t^(1/2:ℝ) := by
    dsimp only [f]
    rw [integral_rpow (Or.inl (by norm_num : (-1:ℝ)< -(1/2:ℝ)))]
    norm_num [div_eq_mul_inv,mul_comm]
  have he' : (∫ r in (0:ℝ)..t,f (t-r)) = 2*t^(1/2:ℝ) := by
    simpa only [sub_self,sub_zero,he] using (intervalIntegral.integral_comp_sub_left f t (a := (0:ℝ)) (b := t))
  have hp (x : ℝ) (hx : 0 < x) : (x^(-(1/4:ℝ)))^2 = f x := by
    change _ = x^(-(1/2:ℝ))
    rw [← Real.rpow_mul_natCast hx.le]
    norm_num
  have H' : ∀ᵐ r : ℝ, r ∈ Icc 0 t → G r ≤ C/2*(f (t-r)+f r) := by
    have hn (a : ℝ) : ∀ᵐ r : ℝ, r ≠ a := by
      apply ae_iff.mpr
      classical
      simpa only [not_not,ofPred_eq_eq_singleton] using measure_singleton (μ := (volume : Measure ℝ)) a
    filter_upwards [hn t,hn 0] with r hr hr0 hrt
    have hp₀ : 0 < r := lt_of_le_of_ne hrt.1 hr0.symm
    have h := H r ⟨hp₀,lt_of_le_of_ne hrt.2 hr⟩
    have hh := sq_nonneg ((t-r)^(-(1/4:ℝ))-r^(-(1/4:ℝ)))
    rw [sub_sq,hp _ (sub_pos.mpr (lt_of_le_of_ne hrt.2 hr)),hp _ hp₀] at hh
    have h₂ := mul_nonneg hC hh
    linarith only [h,h₂]
  have hb := intervalIntegral.integral_mono_ae_restrict ht.le hi ((hg.add hf).const_mul (C/2))
    (by filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae H'] with r hmem hr using hr hmem)
  change _ ≤ ∫ r in (0:ℝ)..t, C/2*(f (t-r)+f r) at hb
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hg hf,he,he'] at hb
  linarith only [hb]

end KS.Stability
