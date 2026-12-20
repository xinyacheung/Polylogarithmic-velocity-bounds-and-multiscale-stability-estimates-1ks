import KS.Stability.PhysicalSpace.LayerCutoffTrace
import KS.Stability.PhysicalSpace.LinearizedHeightCutoffErrorWindow

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology BigOperators

namespace KS.Stability

set_option maxHeartbeats 1300000 in
/-- On the expanding rectangles, the actual cutoff source paired
with the actual energy weight tends to zero. -/
theorem IsPhysicalLinearizedHeight.regularized_layer_cutoff_error_tendsto {k : ℕ}
    (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0) (hs : 0 < s)
    (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) (ρ : Schwartz)
    (hcρ : HasCompactSupport (ρ : ℝ → ℂ)) (hρ : ∀ x, (ρ x).im = 0)
    (a₀ c₀ : TimeInterval T) (hac₀ : (a₀ : ℝ) ≤ c₀) (h θ : Fin k → ℝ) (hh : ∀ j, 0 < h j) (hθ : ∀ j, 0 ≤ θ j) :
    let a := (s : ℝ)+(a₀ : ℝ)
    let c := (s : ℝ)+(c₀ : ℝ)
    let b := fun t x => ∑ j, physicalKSHeightWeight φ₀ hφ (h j) (θ j) t x
    let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P
      (centeredLinearizedHeightKernel ρ)
    let U := physicalKSHeightSlope φ₀ hφ
    let S := fun (n : ℕ) t =>
      let R := (n : ℝ)+1
      let χ := physicalLinearizedHeightCutoff R
      ∫ x in -(3*R)..3*R,
        Real.exp (-2*b t x) * χ x * V t x * linearizedHeightCutoffSource χ (V t) (U t) x
    (∀ n, IntervalIntegrable (S n) volume a c) ∧ Tendsto (fun n => ∫ t in a..c, S n t) atTop (𝓝 0) := by
  dsimp only
  let a := (s : ℝ)+(a₀ : ℝ)
  let c := (s : ℝ)+(c₀ : ℝ)
  have hac : a ≤ c := add_le_add (le_refl _) hac₀
  let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc a c)).prod volume
  let u := fun t : ℝ => Set.projIcc 0 (T : ℝ) T.property (t-s)
  let τ := fun t => (s : ℝ)+(u t : ℝ)
  let tcoord := fun t => (Set.projIcc a c hac t : ℝ)
  let b := fun t x => ∑ j, physicalKSHeightWeight φ₀ hφ (h j) (θ j) t x
  let U := physicalKSHeightSlope φ₀ hφ
  let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P
    (centeredLinearizedHeightKernel ρ)
  let F (R : ℝ) (p : ℝ × ℝ) :=
    let χ := physicalLinearizedHeightCutoff R
    Real.exp (-2*b (tcoord p.1) p.2) * χ p.2 *
      V (τ p.1) p.2 * linearizedHeightCutoffSource χ (V (τ p.1)) (U (tcoord p.1)) p.2
  have ha : 0 < a := add_pos_of_pos_of_nonneg hs a₀.property.1
  obtain ⟨B,_,herr₀⟩ := hP.regularized_cutoff_error_window φ₀ hφ s T hs P₀ P ρ hcρ hρ
    a₀ c₀ hac₀ (θ := 0) (h := 1) (by norm_num)
  let cl := fun p : ℝ × ℝ => (tcoord p.1,p.2)
  have hc : Continuous cl :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd
  have hb : ContinuousOn (Function.uncurry b) (Ioi (0 : ℝ) ×ˢ univ) := by
    apply continuousOn_finsetSum
    intro j _
    exact continuousOn_const.mul (physicalKSHeightGap_continuousOn_positive φ₀ hφ (hh j))
  have hbc : Continuous (Function.uncurry b ∘ cl) :=
    hb.comp_continuous hc (fun p => ⟨ha.trans_le (Set.projIcc a c hac p.1).property.1,mem_univ _⟩)
  let w := fun p : ℝ × ℝ => Real.exp (-2*b (tcoord p.1) p.2)
  have hw : Measurable w := (Real.continuous_exp.comp (continuous_const.mul hbc)).measurable
  have hcap : ∀ᵐ p ∂μ, |w p| ≤ 1 := Eventually.of_forall fun p => by
    dsimp only [w]
    rw [abs_of_pos (Real.exp_pos _), ← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have H := physicalKSLayerWeight_nonneg φ₀ hφ h θ hh hθ
      (ha.trans_le (Set.projIcc a c hac p.1).property.1) p.2
    change 0 ≤ b (tcoord p.1) p.2 at H
    linarith
  have herr (R : ℝ) (hR : 1 ≤ R) : Integrable (F R) μ ∧ (∫ p, |F R p| ∂μ) ≤ B/R := by
    let χ := physicalLinearizedHeightCutoff R
    let f := fun p : ℝ × ℝ => χ p.2*V (τ p.1) p.2*
      linearizedHeightCutoffSource χ (V (τ p.1)) (U (tcoord p.1)) p.2
    have H : Integrable f μ ∧ (∫ p, |f p| ∂μ) ≤ B/R := by
      simpa only [physicalKSHeightWeight,zero_div,zero_mul,mul_zero,Real.exp_zero,one_mul] using herr₀ R hR
    have E : F R = fun p => w p*f p := by
      funext p
      dsimp only [F,w,f,χ]
      ring
    rw [E]
    obtain ⟨hi,hb⟩ := weighted_integrable_abs_le μ f w H.1 hw hcap
    exact ⟨hi,hb.trans H.2⟩

  have hBlim : Tendsto (fun n : ℕ => B/((n : ℝ)+1)) atTop (𝓝 0) := by
    have hN : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hN).const_mul B
  have hlim : Tendsto (fun n : ℕ => ∫ p, F ((n : ℝ)+1) p ∂μ) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) hBlim
    have hR : 1 ≤ (n : ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have hn := norm_integral_le_integral_norm (f := F ((n : ℝ)+1)) (μ := μ)
    simp only [Real.norm_eq_abs] at hn
    exact hn.trans (herr _ hR).2
  let S := fun (n : ℕ) t =>
    let R := (n : ℝ)+1
    let χ := physicalLinearizedHeightCutoff R
    ∫ x in -(3*R)..3*R,
      Real.exp (-2*b t x) * χ x * V t x * linearizedHeightCutoffSource χ (V t) (U t) x
  have heq (n : ℕ) (t : ℝ) (ht : t ∈ Ioc a c) :
      S n t = ∫ x, F ((n : ℝ)+1) (t,x) := by
    let R := (n : ℝ)+1
    let χ := physicalLinearizedHeightCutoff R
    have hR : 0 < R := by dsimp [R]; positivity
    have htI : t ∈ Icc a c := ⟨ht.1.le,ht.2⟩
    have hτ : τ t = t := by
      have h : t - (s : ℝ) ∈ Icc 0 (T : ℝ) := by
        exact ⟨by linarith [htI.1,a₀.property.1], by linarith [htI.2,c₀.property.2]⟩
      have he : (u t : ℝ) = t-(s : ℝ) := congrArg Subtype.val
        (Set.projIcc_of_mem (a := (0 : ℝ)) (b := (T : ℝ)) T.property h)
      change (s : ℝ)+(u t : ℝ) = t
      linarith only [he]
    have htc : tcoord t = t := congrArg Subtype.val (Set.projIcc_of_mem hac htI)
    have hF (x : ℝ) : F R (t,x) =
        Real.exp (-2*b t x) * χ x * V t x *
          linearizedHeightCutoffSource χ (V t) (U t) x := by
      dsimp only [F]
      rw [hτ,htc]
    change (∫ x in -(3*R)..3*R, Real.exp (-2*b t x) * χ x * V t x *
      linearizedHeightCutoffSource χ (V t) (U t) x) = ∫ x, F R (t,x)
    rw [← funext hF, intervalIntegral.integral_of_le (show -(3*R) ≤ 3*R by linarith)]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hout : 2*R < |x| := by
      by_contra! h
      exact hx ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩
    have hz : χ x = 0 := (physicalLinearizedHeightCutoff_geometry hR x).2.2.2 hout 0
    rw [hF,hz,mul_zero,zero_mul,zero_mul]

  change (∀ n, IntervalIntegrable (S n) volume a c) ∧
    Tendsto (fun n => ∫ t in a..c, S n t) atTop (𝓝 0)
  have hi (n : ℕ) : Integrable (F ((n : ℝ)+1)) μ :=
    (herr _ (le_add_of_nonneg_left (Nat.cast_nonneg n))).1
  refine ⟨?_,?_⟩
  · intro n
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hac).mpr
    exact (hi n).integral_prod_left.congr
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => (heq n t ht).symm)
  · refine hlim.congr' (Eventually.of_forall fun n => ?_)
    change (∫ p, F ((n : ℝ)+1) p ∂μ) = ∫ t in a..c, S n t
    rw [integral_prod _ (hi n),intervalIntegral.integral_of_le hac]
    exact setIntegral_congr_fun measurableSet_Ioc (fun t ht => (heq n t ht).symm)

end KS.Stability
