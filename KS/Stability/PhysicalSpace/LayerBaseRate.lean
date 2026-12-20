import KS.Stability.PhysicalSpace.LayerIntegratedSignedEnergy
import KS.Stability.Estimates.AccumulatedRateGronwall
import KS.Stability.Estimates.FootBoundRestriction

open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology BigOperators

namespace KS.Stability

set_option maxHeartbeats 2600000 in
/-- Uniformly bounded pressure gives the base propagation estimate for
the actual primitive in one fixed finite-layer weight. The rate is
physical, and the same weight is used at the initial and final traces. -/
theorem IsPhysicalLinearizedHeight.layer_energy_bounded_pressure_base {k : ℕ}
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (s T : ℝ≥0) (hs : 0 < s)
    (P₀ : H1) (P : C(TimeInterval T,H1))
    (hP : IsPhysicalLinearizedHeight φ hφ s T P₀ P) (c₀ : TimeInterval T)
    (h θ V E : Fin k → ℝ) (hh : ∀ j, 0 < h j) (hθ : ∀ j, 0 ≤ θ j) (hV : ∀ j, 0 ≤ V j)
    (hE₀ : ∀ j, 0 ≤ E j) (C Q : ℝ)
    (hbudget : 513*C^2*(∑ j, θ j*V j^(2/3 : ℝ))^3 ≤ 2)
    (hq : ∀ t ∈ Icc (s : ℝ) ((s : ℝ)+(c₀ : ℝ)), ∀ x,
      |deriv (physicalKSHeightSlope φ hφ t) x| ≤ Q)
    (hd : ∀ t ∈ Icc (s : ℝ) ((s : ℝ)+(c₀ : ℝ)), ∀ j x,
      |deriv (physicalKSHeightGap φ hφ (h j) t) x| ≤ C*V j)
    (hE : ∀ t ∈ Icc (s : ℝ) ((s : ℝ)+(c₀ : ℝ)), ∀ j x,
      ∀ y ∈ Icc
        (physicalKSLeftFoot φ hφ (h j) (a := (s : ℝ)) (b := (s : ℝ)+(c₀ : ℝ))
          (le_add_of_nonneg_right c₀.property.1) (t,x))
        (physicalKSRightFoot φ hφ (h j) (a := (s : ℝ)) (b := (s : ℝ)+(c₀ : ℝ))
          (le_add_of_nonneg_right c₀.property.1) (t,x)),
        |physicalKSHeightLinearTerm φ hφ t y| ≤ E j) :
    let z := (∑ j, θ j)*Q
    let K := 4+(1+65*z^2)/4+17*(z^2+(∑ j, θ j/h j)^2)+(∑ j, θ j*E j)/2
    let Et := fun u : TimeInterval T => ∫ x,
      (Real.exp (-(∑ j, physicalKSHeightWeight φ hφ (h j) (θ j) ((s : ℝ)+(u : ℝ)) x)) *
        (h1Representative (P u) x).re)^2/2
    Et c₀ ≤ Et (initialTime T)*Real.exp ((2*K+Q)*(c₀ : ℝ)) := by
  dsimp only
  let z := (∑ j, θ j)*Q
  let K := 4+(1+65*z^2)/4+17*(z^2+(∑ j, θ j/h j)^2)+(∑ j, θ j*E j)/2
  let a := (s : ℝ)
  let c := (s : ℝ)+(c₀ : ℝ)
  have hac : a ≤ c := le_add_of_nonneg_right c₀.property.1
  let Et := fun u : TimeInterval T => ∫ x,
    (Real.exp (-(∑ j, physicalKSHeightWeight φ hφ (h j) (θ j) ((s : ℝ)+(u : ℝ)) x)) *
      (h1Representative (P u) x).re)^2/2
  let u := fun t : ℝ => Set.projIcc 0 (T : ℝ) T.property (t-s)
  let f := fun t => Et (u t)
  let L := 2*K+Q
  have hQ : 0 ≤ Q := (abs_nonneg _).trans (hq a ⟨le_rfl,hac⟩ 0)
  have hL : 0 ≤ L := by
    have H := Finset.sum_nonneg fun j (_ : j ∈ (Finset.univ : Finset (Fin k))) =>
      mul_nonneg (hθ j) (hE₀ j)
    dsimp only [L,K]
    positivity
  have hf : Continuous f :=
    (physicalLayer_trace_time_continuous φ hφ s T hs P h θ hh hθ).comp
      (continuous_projIcc.comp (continuous_id.sub continuous_const))
  have hua : u a = initialTime T := by
    change Set.projIcc 0 (T : ℝ) T.property ((s : ℝ)-s) = _
    rw [sub_self]
    exact Set.projIcc_of_mem (a := (0 : ℝ)) (b := (T : ℝ)) T.property (initialTime T).property
  have huc : u c = c₀ := by
    change Set.projIcc 0 (T : ℝ) T.property ((s : ℝ)+(c₀ : ℝ)-s) = _
    rw [add_sub_cancel_left]
    exact Set.projIcc_of_mem (a := (0 : ℝ)) (b := (T : ℝ)) T.property c₀.property
  have hstep (t : ℝ) (ht : t ∈ Icc a c) :
      f t ≤ f a + ∫ r in a..t, L*f r := by
    rcases eq_or_lt_of_le ht.1 with h|ht₀
    · simp [← h]
    let v : TimeInterval T := u t
    have hu : t-a ∈ Icc 0 (T : ℝ) :=
      ⟨sub_nonneg.mpr ht.1,by linarith only [ht.2,c₀.property.2]⟩
    have hv : (v : ℝ) = t-a :=
      congrArg Subtype.val (Set.projIcc_of_mem (a := (0 : ℝ)) (b := (T : ℝ)) T.property hu)
    have hvp : 0 < (v : ℝ) := by rw [hv]; exact sub_pos.mpr ht₀
    have hvc : (v : ℝ) ≤ c₀ := by rw [hv]; linarith only [ht.2]
    have hvt : a+(v : ℝ) = t := by rw [hv]; ring
    let c' := a+(v : ℝ)
    have hac' : a ≤ c' := le_add_of_nonneg_right v.property.1
    have hsub : Icc a c' ⊆ Icc a c := Icc_subset_Icc le_rfl (add_le_add (le_refl _) hvc)
    let μ := ((volume : Measure ℝ).restrict (Ioc a c')).prod (volume : Measure ℝ)
    let F := physicalLayerWeakJetCoefficients φ hφ h θ hac'
    let D := physicalLayerSignedFields φ hφ h θ hac'
    obtain ⟨Z,J,hJ,hReal,hbudget'⟩ := hP.layer_energy_signed_from_initial φ hφ s T hs P₀ P
      v hvp h θ V E hh hθ hV C Q hbudget (fun t ht => hq t (hsub ht)) (fun t ht => hd t (hsub ht)) (fun u hu j => foot_bound_restrict φ hφ hac hac' hsub (h j) (E j)
        (fun t ht => hE t ht j) u hu)
    let Y := fun p => Real.exp (-F.1 p)*J 0 p
    have hY : MemLp Y 2 μ := by
      have hb := (physicalLayerWeakJetCoefficients_measurable φ hφ h θ hh hs hac').1
      have hcap : MemLp (fun p => Real.exp (-F.1 p)) ∞ μ := by
        apply memLp_top_of_bound (Real.continuous_exp.measurable.comp hb.neg).aestronglyMeasurable 1
        apply Eventually.of_forall
        intro p
        change ‖Real.exp (-F.1 p)‖ ≤ 1
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        have H := physicalKSLayerWeight_nonneg φ hφ h θ hh hθ
          ((show (0 : ℝ) < s from hs).trans_le (Set.projIcc a c' hac' p.1).property.1) p.2
        change 0 ≤ F.1 p at H
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr H)
      exact hcap.fun_mul (r := 2) (hJ 0).2
    have htime : ∀ᵐ p ∂μ, p.1 ∈ Icc a c' := by
      apply (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Icc)).mpr
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t' ht'
      exact Eventually.of_forall fun _ => ⟨ht'.1.le,ht'.2⟩
    have hS : 0 ≤ ∫ p, D.2.2 p*(Y p)^2 ∂μ := by
      apply integral_nonneg_of_ae
      filter_upwards [htime] with p hp
      have H := (physicalLayerSignedFields_on_window φ hφ h θ hac' hp p.2).2.2
      change D.2.2 p = _ at H
      rw [H]
      exact mul_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hθ j) (sq_nonneg _)) (sq_nonneg _)
    have hG : 0 ≤ ∫ p, D.2.1 p*(Y p)^2 ∂μ := by
      obtain ⟨B,hB,hLip⟩ := physicalKSHeight_space_lipschitz_on φ hφ hs hac'
      apply integral_nonneg_of_ae
      filter_upwards [htime] with p hp
      have H := (physicalLayerSignedFields_on_window φ hφ h θ hac' hp p.2).2.1
      change D.2.1 p = _ at H
      rw [H]
      refine mul_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hθ j) ?_) (sq_nonneg _)
      exact (actual_foot_costs φ hφ (hh j) hs hac' hp hB (hLip p.1 hp) p.2).2.2.2.1
    have hqB : (∫ p, D.1 p*(Y p)^2 ∂μ) ≤ Q*(∫ p, (Y p)^2 ∂μ) := by
      obtain ⟨hqTop,_,_⟩ := physicalLayerSignedFields_memLp φ hφ h θ V hh hθ hs hac' Q C
        (fun t ht => hq t (hsub ht)) (fun t ht => hd t (hsub ht))
      have hi := memLp_one_iff_integrable.mp
        (hqTop.fun_mul (r := 1) (memLp_one_iff_integrable.mpr hY.integrable_sq))
      rw [← integral_const_mul]
      apply integral_mono_ae hi (hY.integrable_sq.const_mul Q)
      filter_upwards [htime] with p hp
      have H := (physicalLayerSignedFields_on_window φ hφ h θ hac' hp p.2).1
      change D.1 p = _ at H
      change D.1 p * (Y p)^2 ≤ Q*(Y p)^2
      rw [H]
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hq p.1 (hsub hp) p.2)) (sq_nonneg _)
    have hmass : (∫ p, (Y p)^2 ∂μ) = 2*(∫ r in a..c', f r) := by
      rw [integral_prod _ hY.integrable_sq,← intervalIntegral.integral_of_le hac',← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr_ae
      filter_upwards with r hr'
      rw [uIoc_of_le hac'] at hr'
      let r' : Ioc (0 : ℝ) (T : ℝ) := ⟨r-s,⟨by linarith [hr'.1],by linarith [hr'.2,v.property.2]⟩⟩
      have hrt : (s : ℝ)+(r' : ℝ) = r := by dsimp [r']; ring
      have hru : u r = (⟨r',⟨r'.property.1.le,r'.property.2⟩⟩ : TimeInterval T) :=
        Set.projIcc_of_mem T.property ⟨r'.property.1.le,r'.property.2⟩
      dsimp only [f,Et]
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      have H := ((physicalLayerWeakJetCoefficients_on_window φ hφ h θ hh hs hac' ⟨hr'.1.le,hr'.2⟩).1 x).1
      have hJ₀ := (hReal r').2 x |>.1
      rw [hrt] at hJ₀
      dsimp only [Y]
      change F.1 (r,x) = _ at H
      rw [H,hJ₀,hru]
      have hrt' : (s : ℝ)+((⟨r',⟨r'.property.1.le,r'.property.2⟩⟩ : TimeInterval T) : ℝ) = r := hrt
      rw [hrt']
      ring
    let Y₂ := fun p => Real.exp (-F.1 p)*
      (J 2 p-2*F.2.1 p*J 1 p+((F.2.1 p)^2-F.2.2.1 p)*J 0 p)
    have h₂ : 0 ≤ ∫ p, (Y₂ p)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    change Et v-Et (initialTime T)+(∫ p, (Y₂ p)^2 ∂μ)/4+
      (∫ p, D.2.2 p*(Y p)^2 ∂μ)/8+(∫ p, D.2.1 p*(Y p)^2 ∂μ)/2 ≤
        (∫ p, D.1 p*(Y p)^2 ∂μ)/2+K*(∫ p, (Y p)^2 ∂μ) at hbudget'
    rw [hmass] at hbudget' hqB
    rw [intervalIntegral.integral_const_mul]
    change Et v ≤ Et (u a)+L*(∫ r in a..t, f r)
    have heq : (∫ r in a..t, f r) = ∫ r in a..c', f r :=
      congrArg (fun b => ∫ r in a..b, f r) hvt.symm
    rw [heq,hua]
    dsimp only [L]
    linarith only [hbudget',hqB,h₂,hS,hG]
  have hgr := accumulated_rate_gronwall f (fun _ => L) hac
    (intervalIntegrable_const) ((continuous_const.mul hf).intervalIntegrable a c)
    (Eventually.of_forall fun _ => hL) hstep
  have ch : c-a = (c₀ : ℝ) := by dsimp [a,c]; ring
  simpa only [f,huc,hua,intervalIntegral.integral_const,smul_eq_mul,ch,mul_comm (c₀ : ℝ) L] using hgr


end KS.Stability