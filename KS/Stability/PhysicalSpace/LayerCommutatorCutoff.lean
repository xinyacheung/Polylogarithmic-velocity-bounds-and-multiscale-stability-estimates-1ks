import KS.Stability.PhysicalSpace.LinearizedHeightCommutatorWindow
import KS.Stability.PhysicalSpace.LinearizedHeightCutoffTraces
import KS.Stability.PhysicalSpace.LayerWeakJetCoefficients
import KS.Stability.PhysicalSpace.LayerCutoffTrace

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology

namespace KS.Stability

set_option maxHeartbeats 1300000 in
/-- Removing the spatial cutoff retains the actual drift commutator.
This is the third limit for the same rectangle, after the bulk and
the endpoint traces; the commutator goes to zero only as the kernel
radius subsequently tends to zero. -/
theorem IsPhysicalLinearizedHeight.regularized_layer_commutator_cutoff_tendsto {k : ℕ}
    (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0) (hs : 0 < s)
    (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) (ρ : Schwartz) (ε : ℝ)
    (hcρ : HasCompactSupport (ρ : ℝ → ℂ)) (hρ : ∀ x, (ρ x).im = 0)
    (hρ₀ : ∀ x, 0 ≤ (ρ x).re) (hm : (∫ x, (ρ x).re) = 1)
    (hε : ∀ x, ε < |x| → (ρ x).re = 0)
    (a₀ c₀ : TimeInterval T) (ha₀ : 0 < (a₀ : ℝ)) (hac₀ : (a₀ : ℝ) ≤ c₀)
    (h θ : Fin k → ℝ) (hh : ∀ j, 0 < h j) (hθ : ∀ j, 0 ≤ θ j) :
    let a := (s : ℝ)+(a₀ : ℝ)
    let c := (s : ℝ)+(c₀ : ℝ)
    let hac : a ≤ c := add_le_add (le_refl _) hac₀
    let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc a c)).prod volume
    let u := fun t : ℝ => Set.projIcc 0 (T : ℝ) T.property (t-s)
    let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P
      (centeredLinearizedHeightKernel ρ)
    let b := fun t x => ∑ j, physicalKSHeightWeight φ₀ hφ (h j) (θ j) t x
    let U := physicalKSHeightSlope φ₀ hφ
    let Vc := fun p : ℝ × ℝ => V ((s : ℝ)+(u p.1 : ℝ)) p.2
    let bc := (physicalLayerWeakJetCoefficients φ₀ hφ h θ hac).1
    ∃ C : ℝ × ℝ → ℝ, Continuous C ∧ Integrable (fun p => (C p)^2) μ ∧
      (∀ t ∈ Icc a c, ∀ x, C (t,x) = centeredLinearizedHeightDriftError ρ (U t)
        (fun y => ((h1D1 (P (u t))) y).re) x) ∧
      let S := fun (n : ℕ) t =>
        let R := (n : ℝ)+1
        let χ := physicalLinearizedHeightCutoff R
        ∫ x in -(3*R)..3*R,
          (χ x)^2 * (Real.exp (-2*b t x) * V t x *
            centeredLinearizedHeightDriftError ρ (U t) (fun y => ((h1D1 (P (u t))) y).re) x)
      (∀ n, IntervalIntegrable (S n) volume a c) ∧
        Tendsto (fun n => ∫ t in a..c, S n t) atTop (𝓝 (∫ p, Real.exp (-2*bc p)*Vc p*C p ∂μ)) := by
  dsimp only
  let a := (s : ℝ)+(a₀ : ℝ)
  let c := (s : ℝ)+(c₀ : ℝ)
  have hac : a ≤ c := add_le_add (le_refl _) hac₀
  have ha : 0 < a := add_pos_of_pos_of_nonneg hs a₀.property.1
  let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc a c)).prod volume
  let u := fun t : ℝ => Set.projIcc 0 (T : ℝ) T.property (t-s)
  let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P
    (centeredLinearizedHeightKernel ρ)
  let Vc := fun p : ℝ × ℝ => V ((s : ℝ)+(u p.1 : ℝ)) p.2
  let b := fun t x => ∑ j, physicalKSHeightWeight φ₀ hφ (h j) (θ j) t x
  let bc := (physicalLayerWeakJetCoefficients φ₀ hφ h θ hac).1
  let U := physicalKSHeightSlope φ₀ hφ
  obtain ⟨B,hB,hcomm⟩ := hP.centered_kernel_commutator_window φ₀ hφ s T P₀ P a₀ c₀ ha₀ hac₀
  obtain ⟨C,hC,hCeq,hC₂,hbound⟩ := hcomm ρ ε hcρ hρ₀ hm hε
  refine ⟨C,hC,hC₂,hCeq,?_⟩
  have hb : Measurable bc := (physicalLayerWeakJetCoefficients_measurable φ₀ hφ h θ hh ha hac).1
  have hVc : Continuous Vc := by
    simpa only [iteratedDeriv_zero] using
      hP.regularized_jet_joint_continuous φ₀ hφ s T P₀ P ρ hcρ 0
  have hV₂ : Integrable (fun p => (Vc p)^2) μ := by
    simpa only [iteratedDeriv_zero] using
      hP.regularized_jet_window_sq_integrable φ₀ hφ s T P₀ P ρ hcρ hρ 0 a c
  have hE (p : ℝ × ℝ) : Real.exp (-2*bc p) ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have H := physicalKSLayerWeight_nonneg φ₀ hφ h θ hh hθ
      (ha.trans_le (Set.projIcc a c hac p.1).property.1) p.2
    change 0 ≤ bc p at H
    linarith
  let g := fun p => Real.exp (-2*bc p)*Vc p*C p
  let G := fun p => (1 : ℝ) * (((Vc p)^2+(C p)^2)/2)
  have hG : Integrable G μ := ((hV₂.add hC₂).div_const 2).const_mul _
  have hgm : Measurable g :=
    (((Real.continuous_exp.measurable.comp (measurable_const.mul hb)).mul hVc.measurable).mul hC.measurable)
  have hg : Integrable g μ := by
    apply hG.mono' hgm.aestronglyMeasurable
    filter_upwards with p
    dsimp only [g,G]
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _),mul_assoc]
    have h := sq_nonneg (|Vc p|-|C p|)
    rw [sub_sq,sq_abs,sq_abs] at h
    exact mul_le_mul (hE p) (by linarith) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (by norm_num)
  let F (n : ℕ) (p : ℝ × ℝ) := (physicalLinearizedHeightCutoff ((n : ℝ)+1) p.2)^2*g p
  have hF (n : ℕ) : Integrable (F n) μ := by
    let R := (n : ℝ)+1
    have hR : 0 < R := by dsimp [R]; positivity
    have hχ : Measurable (fun p : ℝ × ℝ => physicalLinearizedHeightCutoff R p.2) :=
      (physicalLinearizedHeightCutoff_smooth R).continuous.measurable.comp measurable_snd
    exact hg.bdd_mul (hχ.pow_const 2).aestronglyMeasurable (c := 1)
      (Eventually.of_forall fun p => by
        obtain ⟨h0,h1,_,_⟩ := physicalLinearizedHeightCutoff_geometry hR p.2
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        simpa using pow_le_pow_left₀ h0 h1 2)
  have hlim : Tendsto (fun n => ∫ p, F n p ∂μ) atTop (𝓝 (∫ p, g p ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun p => ‖g p‖)
    · exact fun n => (hF n).aestronglyMeasurable
    · exact hg.norm
    · intro n
      filter_upwards with p
      have hR : 0 < (n : ℝ)+1 := by positivity
      obtain ⟨h0,h1,_,_⟩ := physicalLinearizedHeightCutoff_geometry hR p.2
      have hχ : (physicalLinearizedHeightCutoff ((n : ℝ)+1) p.2)^2 ≤ 1 := by
        simpa using pow_le_pow_left₀ h0 h1 2
      simpa only [F,norm_mul,Real.norm_of_nonneg (sq_nonneg _),one_mul] using
        mul_le_mul_of_nonneg_right hχ (norm_nonneg (g p))
    · filter_upwards with p
      apply tendsto_const_nhds.congr'
      obtain ⟨N,hN⟩ := exists_nat_gt |p.2|
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hR : 0 < (n : ℝ)+1 := by positivity
      have hone : physicalLinearizedHeightCutoff ((n : ℝ)+1) p.2 = 1 :=
        (physicalLinearizedHeightCutoff_geometry hR p.2).2.2.1 (by linarith) 0
      simp only [F,hone,one_pow,one_mul]
  let S := fun (n : ℕ) t =>
    let R := (n : ℝ)+1
    let χ := physicalLinearizedHeightCutoff R
    ∫ x in -(3*R)..3*R,
      (χ x)^2 * (Real.exp (-2*b t x) * V t x *
        centeredLinearizedHeightDriftError ρ (U t) (fun y => ((h1D1 (P (u t))) y).re) x)
  have heq (n : ℕ) (t : ℝ) (ht : t ∈ Ioc a c) : S n t = ∫ x, F n (t,x) := by
    let R := (n : ℝ)+1
    have hR : 0 < R := by dsimp [R]; positivity
    have htI : t ∈ Icc a c := ⟨ht.1.le,ht.2⟩
    have hτ : (s : ℝ)+(u t : ℝ) = t := by
      have h : t - (s : ℝ) ∈ Icc 0 (T : ℝ) :=
        ⟨by linarith [htI.1,a₀.property.1],by linarith [htI.2,c₀.property.2]⟩
      have he : (u t : ℝ) = t-(s : ℝ) := congrArg Subtype.val
        (Set.projIcc_of_mem (a := (0 : ℝ)) (b := (T : ℝ)) T.property h)
      linarith only [he]
    have hFe (x : ℝ) : F n (t,x) =
         (physicalLinearizedHeightCutoff R x)^2 * (Real.exp (-2*b t x) * V t x *
           centeredLinearizedHeightDriftError ρ (U t) (fun y => ((h1D1 (P (u t))) y).re) x) := by
      dsimp only [F,g,Vc]
      have hb_eq : bc (t,x) = b t x := ((physicalLayerWeakJetCoefficients_on_window φ₀ hφ h θ hh ha hac htI).1 x).1
      rw [hb_eq,hτ,hCeq t htI]
    change (∫ x in -(3*R)..3*R, (physicalLinearizedHeightCutoff R x)^2 *
      (Real.exp (-2*b t x) * V t x * centeredLinearizedHeightDriftError ρ (U t)
        (fun y => ((h1D1 (P (u t))) y).re) x)) = ∫ x, F n (t,x)
    rw [← funext hFe, intervalIntegral.integral_of_le (show -(3*R) ≤ 3*R by linarith)]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hout : 2*R < |x| := by
      by_contra! h
      exact hx ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩
    have hz : physicalLinearizedHeightCutoff R x = 0 :=
      (physicalLinearizedHeightCutoff_geometry hR x).2.2.2 hout 0
    rw [hFe]
    simp [hz]

  change (∀ n, IntervalIntegrable (S n) volume a c) ∧
    Tendsto (fun n => ∫ t in a..c, S n t) atTop (𝓝 (∫ p, g p ∂μ))
  refine ⟨?_,?_⟩
  · intro n
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hac).mpr
    exact (hF n).integral_prod_left.congr
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => (heq n t ht).symm)
  · refine hlim.congr' (Eventually.of_forall fun n => ?_)
    change (∫ p, F n p ∂μ) = ∫ t in a..c, S n t
    rw [integral_prod _ (hF n),intervalIntegral.integral_of_le hac]
    exact setIntegral_congr_fun measurableSet_Ioc (fun t ht => (heq n t ht).symm)


end KS.Stability
