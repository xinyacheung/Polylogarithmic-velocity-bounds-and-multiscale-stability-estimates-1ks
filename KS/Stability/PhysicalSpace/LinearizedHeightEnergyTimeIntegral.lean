import KS.Stability.PhysicalSpace.LinearizedHeightTestTime
import KS.Stability.Estimates.GapWeakRectangle

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology

namespace KS.Stability

private theorem absCont_of_real_continuous_derivative (f d : ℝ → ℝ) (a c : ℝ)
    (hd : ∀ t, HasDerivAt f (d t) t) (hc : Continuous d) :
    AbsolutelyContinuousOnInterval f a c := by
  obtain ⟨B, hB⟩ := isCompact_uIcc.bddAbove_image hc.norm.continuousOn (f := fun t => ‖d t‖)
    (K := uIcc a c)
  let K : ℝ≥0 := ⟨max 0 B, le_max_left _ _⟩
  have hL : LipschitzOnWith K f (uIcc a c) := by
    apply (convex_Icc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t _ => (hd t).hasDerivWithinAt)
    intro t ht
    exact_mod_cast (hB (mem_image_of_mem _ ht)).trans (le_max_right 0 B)
  exact hL.absolutelyContinuousOnInterval

private theorem absCont_exp_mul_real {f : ℝ → ℝ} {a c : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a c) (k : ℝ) :
    AbsolutelyContinuousOnInterval (fun r => Real.exp (k * f r)) a c := by
  obtain ⟨B, hB⟩ := isCompact_uIcc.bddAbove_image hf.continuousOn.norm
    (f := fun t => ‖f t‖) (K := uIcc a c)
  let K : ℝ≥0 := ⟨|k| * Real.exp (|k| * max 0 B), by positivity⟩
  have hm : MapsTo f (uIcc a c) (Icc (-max 0 B) (max 0 B)) := by
    intro t ht
    apply abs_le.mp
    simpa only [Real.norm_eq_abs] using
      (hB (mem_image_of_mem _ ht)).trans (le_max_right 0 B)
  have he : LipschitzOnWith K (fun y : ℝ => Real.exp (k * y)) (Icc (-max 0 B) (max 0 B)) := by
    have hd (y : ℝ) : HasDerivAt (fun z : ℝ => Real.exp (k * z)) (Real.exp (k * y) * k) y :=
      by simpa only [id_eq, mul_one] using ((hasDerivAt_id y).const_mul k).exp
    apply (convex_Icc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun y _ => (hd y).hasDerivWithinAt)
    intro y hy
    have h := abs_le.mpr hy
    have hk : k * y ≤ |k| * max 0 B := calc
      _ ≤ |k * y| := le_abs_self _
      _ = |k| * |y| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    have hnorm : ‖Real.exp (k * y) * k‖ ≤ (K : ℝ) := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hk) (abs_nonneg _)
    exact_mod_cast hnorm
  exact he.comp_absolutelyContinuousOnInterval hm hf

/-- The weighted density of the actual spatially tested primitive satisfies
the time integral with both endpoint traces, at almost every spatial point. -/
theorem physicalKSHeightWeight_ae_regularized_density_time_integral (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T, H1)) (κ : ℝ → Schwartz)
    {h θ a c : ℝ} (hh : 0 < h) (ha : 0 < a) (hac : a ≤ c) :
    let b := physicalKSHeightWeight φ₀ hφ h θ
    let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P κ
    ∀ᵐ x : ℝ,
      let Y := fun t => Real.exp (-b t x) * V t x
      let F := fun t => Real.exp (-b t x) * Y t *
        (linearizedHeightWeakRHS φ₀ hφ s T P (κ x) (t - s)).re -
          deriv (fun v => b v x) t * (Y t)^2
      IntervalIntegrable F volume a c ∧
        (∫ t in a..c, F t) = (Y c)^2 / 2 - (Y a)^2 / 2 := by
  dsimp only
  let b := physicalKSHeightWeight φ₀ hφ h θ
  let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P κ
  let Δ := physicalKSHeightGap φ₀ hφ h
  have hprod := physicalKSHeightWeight_ae_regularized_density_time φ₀ hφ s T P₀ P κ
    (θ := θ) hh ha hac
  have hswap := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae hprod
  filter_upwards [Measure.ae_ae_of_ae_prod hswap] with x hx
  let Y := fun t => Real.exp (-b t x) * V t x
  let E := fun t => (Y t)^2 / 2
  obtain ⟨M, hM⟩ := physicalKSHeightGap_lipschitzOn_rectangle φ₀ hφ
    (c := x) (d := x) hh ha hac
  have hD : LipschitzOnWith M (fun t => Δ t x) (uIcc a c) := by
    rw [uIcc_of_le hac]
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht v hv
    simpa only [dist_prod_same_right] using
      hM.dist_le_mul (t, x) ⟨ht, le_rfl, le_rfl⟩ (v, x) ⟨hv, le_rfl, le_rfl⟩
  have hexp : AbsolutelyContinuousOnInterval (fun t => Real.exp (-b t x)) a c := by
    have hfun : (fun t => Real.exp (-b t x)) = (fun t => Real.exp (-(θ / 2) * Δ t x)) := by
      funext t
      change Real.exp (-(θ / 2 * Δ t x)) = Real.exp (-(θ / 2) * Δ t x)
      rw [neg_mul]
    rw [hfun]
    exact absCont_exp_mul_real hD.absolutelyContinuousOnInterval (-(θ / 2))
  have hV : AbsolutelyContinuousOnInterval (fun t => V t x) a c :=
    absCont_of_real_continuous_derivative _ _ a c
      (fun t => hasDerivAt_linearizedHeightRegularizedValue φ₀ hφ s T P₀ P κ t x)
      (Complex.continuous_re.comp ((continuous_linearizedHeightWeakRHS φ₀ hφ s T P (κ x)).comp
        (continuous_id.sub continuous_const)))
  have hY : AbsolutelyContinuousOnInterval Y a c := hexp.fun_mul hV
  have hE : AbsolutelyContinuousOnInterval E a c := by
    simpa only [E, pow_two, div_eq_mul_inv] using
      (hY.fun_mul hY).fun_mul
        (LipschitzWith.const (α := ℝ) ((2 : ℝ)⁻¹)).lipschitzOnWith.absolutelyContinuousOnInterval
  let F := fun t => Real.exp (-b t x) * Y t *
    (linearizedHeightWeakRHS φ₀ hφ s T P (κ x) (t - s)).re -
      deriv (fun v => b v x) t * (Y t)^2
  have hc : ∀ᵐ t : ℝ, t ≠ c := by
    apply ae_iff.mpr
    classical
    simpa only [not_not, ofPred_eq_eq_singleton] using measure_singleton (μ := (volume : Measure ℝ)) c
  have heq : ∀ᵐ t : ℝ, t ∈ uIoc a c → deriv E t = F t := by
    filter_upwards [hx, hc] with t ht htne hti
    have hz : t ∈ Ioo a c := by
      rw [uIoc_of_le hac] at hti
      exact ⟨hti.1, lt_of_le_of_ne hti.2 htne⟩
    exact (ht hz).deriv
  refine ⟨hE.intervalIntegrable_deriv.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 heq), ?_⟩
  exact (intervalIntegral.integral_congr_ae heq).symm.trans hE.integral_deriv_eq_sub


end KS.Stability
