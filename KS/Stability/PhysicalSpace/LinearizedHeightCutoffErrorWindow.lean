import KS.Stability.PhysicalSpace.LinearizedHeightCutoffTraces
import KS.Stability.PhysicalSpace.LinearizedHeightCutoffErrorPairing
import KS.Stability.PhysicalSpace.LinearizedHeightRegularizedWindowL2

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology

namespace KS.Stability

/-- Uniform integrability of the actual cutoff pairing and its O(R⁻¹)
space-time integral on the fixed-kernel trajectory. -/
theorem IsPhysicalLinearizedHeight.regularized_cutoff_error_window
    (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0) (hs : 0 < s)
    (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) (ρ : Schwartz)
    (hcρ : HasCompactSupport (ρ : ℝ → ℂ)) (hρ : ∀ x, (ρ x).im = 0)
    (a₀ c₀ : TimeInterval T) (hac₀ : (a₀ : ℝ) ≤ c₀) {h θ : ℝ} (hh : 0 < h) :
    let a := (s : ℝ)+(a₀ : ℝ)
    let c := (s : ℝ)+(c₀ : ℝ)
    let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc a c)).prod volume
    let u := fun t : ℝ => Set.projIcc 0 (T : ℝ) T.property (t-s)
    let τ := fun t => (s : ℝ)+(u t : ℝ)
    let b := physicalKSHeightWeight φ₀ hφ h θ
    let ordered := add_le_add (le_refl (s : ℝ)) hac₀
    let tcoord := fun t => (Set.projIcc a c ordered t : ℝ)
    let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P
      (centeredLinearizedHeightKernel ρ)
    let U := physicalKSHeightSlope φ₀ hφ
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (R : ℝ), 1 ≤ R →
      let χ := physicalLinearizedHeightCutoff R
      let F := fun p : ℝ × ℝ => Real.exp (-2*b (tcoord p.1) p.2) * χ p.2 *
        V (τ p.1) p.2 * linearizedHeightCutoffSource χ (V (τ p.1)) (U (tcoord p.1)) p.2
      Integrable F μ ∧ ∫ p, |F p| ∂μ ≤ B/R := by
  dsimp only
  let a := (s : ℝ)+(a₀ : ℝ)
  let c := (s : ℝ)+(c₀ : ℝ)
  have hac : a ≤ c := add_le_add (le_refl _) hac₀
  have ha : 0 < a := add_pos_of_pos_of_nonneg hs a₀.property.1
  let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc a c)).prod volume
  let u := fun t : ℝ => Set.projIcc 0 (T : ℝ) T.property (t-s)
  let τ := fun t => (s : ℝ)+(u t : ℝ)
  let tcoord := fun t => (Set.projIcc a c hac t : ℝ)
  let b := physicalKSHeightWeight φ₀ hφ h θ
  let U := physicalKSHeightSlope φ₀ hφ
  let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P
    (centeredLinearizedHeightKernel ρ)
  let J := fun n (p : ℝ × ℝ) => iteratedDeriv n (V (τ p.1)) p.2
  let W := fun (p : ℝ × ℝ) => (J 0 p)^2+(J 1 p)^2+(J 2 p)^2+(J 3 p)^2
  have hJ (n : ℕ) : Continuous (J n) :=
    hP.regularized_jet_joint_continuous φ₀ hφ s T P₀ P ρ hcρ n
  have hJ₂ (n : ℕ) : Integrable (fun p => (J n p)^2) μ :=
    hP.regularized_jet_window_sq_integrable φ₀ hφ s T P₀ P ρ hcρ hρ n a c
  have hW : Integrable W μ := (((hJ₂ 0).add (hJ₂ 1)).add (hJ₂ 2)).add (hJ₂ 3)
  let cl := fun p : ℝ × ℝ => (tcoord p.1,p.2)
  have hcl : Continuous cl :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd
  have hcpos (p : ℝ × ℝ) : cl p ∈ Ioi (0 : ℝ) ×ˢ univ :=
    ⟨ha.trans_le (Set.projIcc a c hac p.1).property.1, mem_univ _⟩
  have hbc : Continuous (Function.uncurry b ∘ cl) := by
    have hc : ContinuousOn (Function.uncurry b) (Ioi (0 : ℝ) ×ˢ univ) :=
      continuousOn_const.mul (physicalKSHeightGap_continuousOn_positive φ₀ hφ hh)
    exact hc.comp_continuous hcl hcpos
  have hUc : Continuous (Function.uncurry U ∘ cl) := by
    have hc : ContinuousOn (Function.uncurry U) (Ioi (0 : ℝ) ×ˢ univ) :=
      continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
        (continuousOn_iteratedDeriv_globalHeightRepresentativeTime_joint φ₀ hφ 1 (by norm_num)))
    exact hc.comp_continuous hcl hcpos
  obtain ⟨S,hS,hb⟩ := physicalKSHeightWeight_all_line_bounds φ₀ hφ (θ := θ) hh ha hac
  obtain ⟨L,hL,hUbound⟩ := physicalKSHeightSlope_uniform_bound φ₀ hφ ha hac
  have hU (t x : ℝ) : |U (tcoord t) x| ≤ L :=
    hUbound (tcoord t) (Set.projIcc a c hac t).property x
  obtain ⟨B,hB,hcap⟩ := linearizedHeightCutoffSource_weight_pairing_cap
  let M := Real.exp (2*S)*B*(18+L)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hInt : 0 ≤ ∫ p, W p ∂μ := integral_nonneg fun p => by dsimp [W]; positivity
  refine ⟨M*(∫ p, W p ∂μ),mul_nonneg hM hInt,?_⟩
  intro R hR
  let χ := physicalLinearizedHeightCutoff R
  let F : ℝ × ℝ → ℝ := fun p => Real.exp (-2*b (tcoord p.1) p.2) * χ p.2 *
    V (τ p.1) p.2 * linearizedHeightCutoffSource χ (V (τ p.1)) (U (tcoord p.1)) p.2
  change Integrable F μ ∧ (∫ p, |F p| ∂μ) ≤ _
  have hF : Continuous F := by
    have hc (n : ℕ) (hn : n ≤ 4) : Continuous (iteratedDeriv n χ) :=
      ContDiff.continuous_iteratedDeriv n (physicalLinearizedHeightCutoff_smooth R)
        (by exact_mod_cast hn)
    have hEc : Continuous (fun p : ℝ × ℝ => Real.exp (-2*b (tcoord p.1) p.2)) :=
      Real.continuous_exp.comp (continuous_const.mul hbc)
    have hcc (n : ℕ) (hn : n ≤ 4) : Continuous (fun p : ℝ × ℝ => iteratedDeriv n χ p.2) :=
      (hc n hn).comp continuous_snd
    have hc₀ := hcc 0 (by decide)
    have hc₁ := hcc 1 (by decide)
    have hc₂ := hcc 2 (by decide)
    have hc₃ := hcc 3 (by decide)
    have hc₄ := hcc 4 (by decide)
    have hj₀ := hJ 0
    have hj₁ := hJ 1
    have hj₂ := hJ 2
    have hj₃ := hJ 3
    simp only [iteratedDeriv_zero, iteratedDeriv_one, J] at hc₀ hc₁ hj₀ hj₁
    dsimp only [F,linearizedHeightCutoffSource]
    exact (((hEc.mul hc₀).mul hj₀).mul
      (((((continuous_const.mul hc₁).mul hj₃).add
        ((continuous_const.mul hc₂).mul hj₂)).add
        (((continuous_const.mul hc₃).add (continuous_const.mul hc₁)).mul hj₁)).add
        (((hc₄.add hc₂).add (hUc.mul hc₁)).mul hj₀)))
  have hbnd (p : ℝ × ℝ) : |F p| ≤ (M/R)*W p := by
    have hp := hb (tcoord p.1) (Set.projIcc a c hac p.1).property p.2
    simpa only [F,M,W,J,iteratedDeriv_zero,iteratedDeriv_one] using
      hcap R p.2 (b (tcoord p.1)) (V (τ p.1)) (U (tcoord p.1)) L S hR hL (hU _ _)
        ((neg_le_abs _).trans hp.1)
  have hD := hW.const_mul (M/R)
  have hi : Integrable F μ := hD.mono' hF.aestronglyMeasurable
    (Eventually.of_forall fun p => by simpa only [Real.norm_eq_abs] using hbnd p)
  refine ⟨hi,(integral_mono hi.abs hD hbnd).trans_eq ?_⟩
  rw [integral_const_mul]
  ring


/-- On the expanding rectangles, the actual cutoff source paired
with the actual energy weight tends to zero. -/
theorem IsPhysicalLinearizedHeight.regularized_cutoff_error_tendsto
    (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0) (hs : 0 < s)
    (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) (ρ : Schwartz)
    (hcρ : HasCompactSupport (ρ : ℝ → ℂ)) (hρ : ∀ x, (ρ x).im = 0)
    (a₀ c₀ : TimeInterval T) (hac₀ : (a₀ : ℝ) ≤ c₀) {h θ : ℝ} (hh : 0 < h) :
    let a := (s : ℝ)+(a₀ : ℝ)
    let c := (s : ℝ)+(c₀ : ℝ)
    let b := physicalKSHeightWeight φ₀ hφ h θ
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
  let b := physicalKSHeightWeight φ₀ hφ h θ
  let U := physicalKSHeightSlope φ₀ hφ
  let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P
    (centeredLinearizedHeightKernel ρ)
  let F (R : ℝ) (p : ℝ × ℝ) :=
    let χ := physicalLinearizedHeightCutoff R
    Real.exp (-2*b (tcoord p.1) p.2) * χ p.2 *
      V (τ p.1) p.2 * linearizedHeightCutoffSource χ (V (τ p.1)) (U (tcoord p.1)) p.2
  obtain ⟨B,hB,herr⟩ := hP.regularized_cutoff_error_window φ₀ hφ s T hs P₀ P ρ hcρ hρ
    a₀ c₀ hac₀ (θ := θ) hh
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
