import KS.Stability.PhysicalSpace.LayerEnergyRectangle
import KS.Stability.PhysicalSpace.LayerWeakJetCoefficients
import KS.Stability.PhysicalSpace.LinearizedHeightSpatialFormIntegrable
import KS.Stability.PhysicalSpace.LinearizedHeightCommutatorCutoffLimit

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology

namespace KS.Stability

set_option maxHeartbeats 1800000 in
/-- Rewrite the actual finite rectangle as the three quantities
for which the full-line limits are taken. No limiting or integrability
hypothesis is added to the physical equation. -/
theorem IsPhysicalLinearizedHeight.regularized_layer_cutoff_consolidated_rectangle {k : ℕ}
    (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0) (hs : 0 < s)
    (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) (ρ : Schwartz) (ε : ℝ)
    (hcρ : HasCompactSupport (ρ : ℝ → ℂ)) (hρ : ∀ x, (ρ x).im = 0)
    (hρ₀ : ∀ x, 0 ≤ (ρ x).re) (hm : (∫ x, (ρ x).re) = 1)
    (hε : ∀ x, ε < |x| → (ρ x).re = 0)
    (a₀ c₀ : TimeInterval T) (ha₀ : 0 < (a₀ : ℝ)) (hac₀ : (a₀ : ℝ) ≤ c₀)
    (h θ : Fin k → ℝ) (hh : ∀ j, 0 < h j) {R : ℝ} (hR : 0 < R) :
    let a := (s : ℝ) + (a₀ : ℝ)
    let c := (s : ℝ) + (c₀ : ℝ)
    let hac : a ≤ c := add_le_add (le_refl _) hac₀
    let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P (centeredLinearizedHeightKernel ρ)
    let b := fun t x => ∑ j, physicalKSHeightWeight φ₀ hφ (h j) (θ j) t x
    let A := fun t => deriv (b t)
    let U := physicalKSHeightSlope φ₀ hφ
    let u := fun t : ℝ => Set.projIcc 0 (T : ℝ) T.property (t-s)
    let m := (physicalLayerWeakJetCoefficients φ₀ hφ h θ hac).2.2.2
    let χ := physicalLinearizedHeightCutoff R
    let C := fun t x => centeredLinearizedHeightDriftError ρ (U t)
      (fun y => ((h1D1 (P (u t))) y).re) x
    let E := fun t x => linearizedHeightCutoffSource χ (V t) (U t) x
    let Y := fun t x => Real.exp (-b t x) * (χ x * V t x)
    let l := -(3*R)
    let r := 3*R
    (∫ t in a..c,
        (∫ x in l..r,
          -((deriv (deriv (Y t)) x + A t x^2 * Y t x)^2) +
          (2*A t x*deriv (Y t) x + deriv (A t) x * Y t x)^2 +
          deriv (Y t) x^2 - (A t x*Y t x)^2 + m (t,x)*(Y t x)^2) +
        (∫ x in l..r, (χ x)^2*(Real.exp (-2*b t x) * V t x * C t x)) +
        (∫ x in l..r, Real.exp (-2*b t x) * χ x * V t x * E t x)) =
      (∫ x in l..r, (Y c x)^2/2) - (∫ x in l..r, (Y a x)^2/2) := by
  dsimp only
  let a := (s : ℝ)+(a₀ : ℝ)
  let c := (s : ℝ)+(c₀ : ℝ)
  have hac : a ≤ c := add_le_add (le_refl _) hac₀
  have ha : 0 < a := add_pos_of_pos_of_nonneg hs a₀.property.1
  let l := -(3*R)
  let r := 3*R
  have hlr : l ≤ r := by dsimp [l,r]; linarith
  let χ := physicalLinearizedHeightCutoff R
  let b := fun t x => ∑ j, physicalKSHeightWeight φ₀ hφ (h j) (θ j) t x
  let A := fun t => deriv (b t)
  let U := physicalKSHeightSlope φ₀ hφ
  let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P (centeredLinearizedHeightKernel ρ)
  let u := fun t : ℝ => Set.projIcc 0 (T : ℝ) T.property (t-s)
  let Y := fun t x => Real.exp (-b t x) * (χ x * V t x)
  let E := fun t x => linearizedHeightCutoffSource χ (V t) (U t) x
  let C := fun t x => centeredLinearizedHeightDriftError ρ (U t)
    (fun y => ((h1D1 (P (u t))) y).re) x
  let m := (physicalLayerWeakJetCoefficients φ₀ hφ h θ hac).2.2.2
  have hlbig : 2*R < |l| := by dsimp [l]; rw [abs_neg,abs_of_pos (by positivity)]; linarith
  have hrbig : 2*R < |r| := by dsimp [r]; rw [abs_of_pos (by positivity)]; linarith
  have hl := (physicalLinearizedHeightCutoff_geometry hR l).2.2.2 hlbig
  have hr := (physicalLinearizedHeightCutoff_geometry hR r).2.2.2 hrbig
  have hχ := physicalLinearizedHeightCutoff_smooth R
  have h0 := hP.regularized_layer_cutoff_energy_rectangle φ₀ hφ s T hs P₀ P ρ hcρ hρ χ hχ
    a₀ c₀ ha₀ hac₀ h θ hh hlr (hl 0) (hr 0)
    (by simpa only [iteratedDeriv_one] using hl 1) (by simpa only [iteratedDeriv_one] using hr 1)
  obtain ⟨_,_,hComm⟩ := hP.centered_kernel_commutator_window φ₀ hφ s T P₀ P a₀ c₀ ha₀ hac₀
  obtain ⟨C',hCont,hCe,_,_⟩ := hComm ρ ε hcρ hρ₀ hm hε
  dsimp only at h0
  rw [← intervalIntegral.integral_sub]
  · refine Eq.trans ?_ h0
    apply intervalIntegral.integral_congr
    intro t ht
    have htI : t ∈ Icc a c := by
      change t ∈ uIcc a c at ht
      rwa [uIcc_of_le hac] at ht
    have htt : 0 < t := ha.trans_le htI.1
    have hτ : (s : ℝ)+(u t : ℝ) = t := by
      have hh' : t-(s : ℝ) ∈ Icc 0 (T : ℝ) :=
        ⟨by linarith [htI.1,a₀.property.1],by linarith [htI.2,c₀.property.2]⟩
      have he : (u t : ℝ) = t-(s : ℝ) := congrArg Subtype.val
        (Set.projIcc_of_mem (a := (0 : ℝ)) (b := (T : ℝ)) T.property hh')
      linarith only [he]
    have hV₄ : ContDiff ℝ 4 (V t) := by
      have hv := hP.regularizedValue_contDiff_four φ₀ hφ s T P₀ P ρ hcρ (u t)
      change ContDiff ℝ 4 (fun x => V ((s : ℝ)+(u t : ℝ)) x) at hv
      rw [hτ] at hv
      exact hv
    let W := fun x => χ x * V t x
    have hW₄ : ContDiff ℝ 4 W := hχ.mul hV₄
    obtain ⟨hb,_,B,hA⟩ := physicalKSLayerWeight_spatial φ₀ hφ h θ hh htt
    have hN := linearizedHeight_spatial_form_intervalIntegrable (b t) W hb hA
      (hW₄.of_le (by decide)) l r hlr
    let M := fun (t x : ℝ) => ∑ j, (θ j/2)*(physicalKSHeightLinearTerm φ₀ hφ t x -
      physicalKSFootError φ₀ hφ (h j) hac (t,x) + physicalKSFootGeometry φ₀ hφ (h j) hac (t,x) +
      (deriv (physicalKSHeightGap φ₀ hφ (h j) t) x)^2/2)
    have hm' (x : ℝ) : m (t,x) = deriv (U t) x / 2 - M t x :=
      ((physicalLayerWeakJetCoefficients_on_window φ₀ hφ h θ hh ha hac htI).1 x).2.2
    have hY : Continuous (Y t) := (Real.continuous_exp.comp hb.continuous.neg).mul hW₄.continuous
    have hU₀ := (globalHeightRepresentativeTime_spatial_and_timePDE φ₀ hφ t htt).1
    have hd₃ : ContDiff ℝ 3 (deriv (fun x => globalHeightRepresentativeTime φ₀ hφ t x)) := hU₀.deriv'
    have hU₁ : ContDiff ℝ 1 (U t) := by
      unfold U physicalKSHeightSlope
      rw [iteratedDeriv_one]
      exact contDiff_const.mul (Complex.reCLM.contDiff.comp (hd₃.of_le (by norm_num)))
    let rect := Icc a c ×ˢ Icc l r
    have hMv : BoundedMeasurableOnRect rect (Function.uncurry M) := by
      apply boundedMeasurableOnRect_fin_sum
      intro j
      obtain ⟨_,_,hd,he,hec,hG⟩ := physicalKSHeightGap_rectangle_fields φ₀ hφ
        (c := l) (d := r) (hh j) ha hac
      refine ((BoundedMeasurableOnRect.const (θ j/2)).mul
        (((he.sub hec).add hG).add ((hd.mul hd).mul (BoundedMeasurableOnRect.const (1/2))))).congr ?_
      rintro ⟨v,x⟩ hmem
      dsimp only [Function.uncurry]
      ring
    have hMi := hMv.intervalIntegrable_slice hlr (t := t) (fun x hx => ⟨htI,hx⟩)
    have hmat : IntervalIntegrable (fun x => m (t,x)*(Y t x)^2) volume l r := by
      simp_rw [hm']
      exact (((hU₁.continuous_deriv_one.div_const 2).intervalIntegrable _ _).sub hMi).mul_continuousOn
        (hY.pow 2).continuousOn
    have hC : Continuous (C t) := by
      have heq : C t = fun x => C' (t,x) := funext fun x => (hCe t htI x).symm
      rw [heq]
      exact hCont.comp (continuous_const.prodMk continuous_id)
    have hE : Continuous (E t) := by
      dsimp only [E,linearizedHeightCutoffSource]
      have hχj (n : ℕ) (hn : n ≤ 4) := ContDiff.continuous_iteratedDeriv n hχ (by exact_mod_cast hn)
      have hVj (n : ℕ) (hn : n ≤ 4) := ContDiff.continuous_iteratedDeriv n hV₄ (by exact_mod_cast hn)
      have hχ₁ := hχj 1 (by decide)
      have hV₁ := hVj 1 (by decide)
      have hχ₂ := hχj 2 (by decide)
      have hχ₃ := hχj 3 (by decide)
      have hχ₄ := hχj 4 (by decide)
      have hV₂ := hVj 2 (by decide)
      have hV₃ := hVj 3 (by decide)
      have hVc := hV₄.continuous
      have hUc := hU₁.continuous
      simp only [iteratedDeriv_one] at hχ₁ hV₁
      fun_prop
    have hEx : Continuous (fun x => Real.exp (-2*b t x)) :=
      Real.continuous_exp.comp (continuous_const.mul hb.continuous)
    have hCi := ((hχ.continuous.pow 2).mul ((hEx.mul hV₄.continuous).mul hC)).intervalIntegrable
      (μ := volume) l r
    have hEi := (((hEx.mul hχ.continuous).mul hV₄.continuous).mul hE).intervalIntegrable
      (μ := volume) l r
    let N := fun x => -((deriv (deriv (Y t)) x + A t x^2 * Y t x)^2) +
      (2*A t x*deriv (Y t) x + deriv (A t) x * Y t x)^2 +
      deriv (Y t) x^2 - (A t x*Y t x)^2
    let C₁ := fun x => (χ x)^2*(Real.exp (-2*b t x) * V t x * C t x)
    let E₁ := fun x => Real.exp (-2*b t x) * χ x * V t x * E t x
    change IntervalIntegrable N volume l r at hN
    change IntervalIntegrable C₁ volume l r at hCi
    change IntervalIntegrable E₁ volume l r at hEi
    change (∫ x in l..r, N x + m (t,x)*(Y t x)^2) +
      (∫ x in l..r, C₁ x) + (∫ x in l..r, E₁ x) =
      (∫ x in l..r, N x) + (∫ x in l..r, (deriv (U t) x / 2 - M t x)*(Y t x)^2) +
        (∫ x in l..r, Real.exp (-b t x)*Y t x*(χ x*C t x+E t x))
    rw [intervalIntegral.integral_add hN hmat, add_assoc, ← intervalIntegral.integral_add hCi hEi]
    simp_rw [hm']
    congr 1
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only [Y,C₁,E₁]
    rw [show Real.exp (-2*b t x) = (Real.exp (-b t x))^2 by
      rw [pow_two, ← Real.exp_add]; congr 1; ring]
    ring
  · have hcPos : 0 < c := ha.trans_le hac
    obtain ⟨hbc,_,_⟩ := physicalKSLayerWeight_spatial φ₀ hφ h θ hh hcPos
    have hVc := (hP.regularizedValue_contDiff_four φ₀ hφ s T P₀ P ρ hcρ c₀).continuous
    exact ((((Real.continuous_exp.comp hbc.continuous.neg).mul (hχ.continuous.mul hVc)).pow 2).div_const 2).intervalIntegrable _ _
  · obtain ⟨hba,_,_⟩ := physicalKSLayerWeight_spatial φ₀ hφ h θ hh ha
    have hVa := (hP.regularizedValue_contDiff_four φ₀ hφ s T P₀ P ρ hcρ a₀).continuous
    exact ((((Real.continuous_exp.comp hba.continuous.neg).mul (hχ.continuous.mul hVa)).pow 2).div_const 2).intervalIntegrable _ _
 

end KS.Stability
