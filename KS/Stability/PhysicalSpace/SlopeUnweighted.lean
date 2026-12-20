import KS.Stability.PhysicalSpace.SlopeDaviesPropagation
open Set MeasureTheory
open scoped NNReal
namespace KS.Stability

/-- Opposite unit-slope logistic receiver masses at the same origin
sum exactly to the full L² mass, with no factor at each restart. -/
theorem complementary_receiver_mass (f : L2) :
    let W := fun m => weightMul (fun x => (Real.sqrt (daviesWeight m 0 x) : ℂ))
      (davies_sqrt_weight m 0).1
    ‖W 1 f‖^2+‖W (-1) f‖^2=‖f‖^2 := by
  intro W
  have he (m x : ℝ) : 0 ≤ daviesWeight m 0 x := ((davies_weight_caps m 0).2 x).1.le
  have hc (x : ℝ) : daviesWeight 1 0 x+daviesWeight (-1) 0 x=1 := by
    change (1+Real.exp (-(1*(x-0))))⁻¹ + (1+Real.exp (-(-1*(x-0))))⁻¹=1
    simp only [sub_zero,one_mul,neg_one_mul,neg_neg,Real.exp_neg]
    have h := Real.exp_pos x
    field_simp
    ring
  let G := fun m x => daviesWeight m 0 x*‖f x‖^2
  have hh (m : ℝ) : (fun x => ‖W m f x‖^2) =ᵐ[volume] G m := by
    filter_upwards [weight_mul_ae _ (davies_sqrt_weight m 0).1 f] with x hx
    change ‖weightMul _ _ f x‖^2=_
    rw [hx,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (he m x)]
  have hi (m : ℝ) : Integrable (G m) volume := ((Lp.memLp (W m f)).norm.integrable_sq).congr (hh m)
  simp_rw [l2_norm_sq_eq_integral]
  rw [integral_congr_ae (hh 1),integral_congr_ae (hh (-1)),← integral_add (hi 1) (hi (-1))]
  apply integral_congr_ae
  filter_upwards with x
  change _ * ‖f x‖^2+_*‖f x‖^2=_
  rw [← add_mul,hc,one_mul]

theorem unweighted_slope_propagation (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) (f : realL2Space) (t : TimeInterval T)
    (k : ℝ) (hk : 1 ≤ k)
    (hcap : ∀ r ∈ Icc (s:ℝ) ((s:ℝ)+t.val), ∀ x, |physicalKSHeightSlope φ hφ r x| ≤ k^3) :
    ‖slopeU φ hφ s T f t‖ ≤ Real.exp (29*k^4*t.val)*‖f‖ := by
  let z := slopeU φ hφ s T f t
  let D := Real.exp (29*k^4*t.val)
  let W := fun m => weightMul (fun x => (Real.sqrt (daviesWeight m 0 x) : ℂ)) (davies_sqrt_weight m 0).1
  have H (m : ℝ) (hm : |m|=1) : ‖W m z‖^2 ≤ D^2*‖W m f.val‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (slope_davies_propagation φ hφ s T hs f t m 0 k hm hk hcap) 2
  have h := add_le_add (H 1 (by norm_num)) (H (-1) (by norm_num))
  rw [← mul_add,complementary_receiver_mass z,complementary_receiver_mass f.val] at h
  change ‖z‖ ≤ D*‖f.val‖
  have hD : 0 ≤ D*‖f.val‖ := mul_nonneg (Real.exp_pos (29*k^4*t.val)).le (norm_nonneg _)
  nlinarith only [h,norm_nonneg z,hD]

end KS.Stability
