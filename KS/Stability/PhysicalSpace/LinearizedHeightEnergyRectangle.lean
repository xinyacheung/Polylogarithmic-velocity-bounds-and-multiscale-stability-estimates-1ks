import KS.Stability.PhysicalSpace.LinearizedHeightEnergyRectangleSpace
import KS.Stability.PhysicalSpace.LinearizedHeightRegularizedContinuity
import KS.Stability.PhysicalSpace.LinearizedHeightConvolutionDrift

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal

namespace KS.Stability

/-- Exact cutoff energy identity on a genuine positive elapsed rectangle.
The four retained terms are the weak spatial form, the actual material
potential, the cutoff-source pairing and the convolution commutator pairing. -/
theorem IsPhysicalLinearizedHeight.regularized_cutoff_energy_rectangle
    (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0) (hs : 0 < s)
    (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) (ρ : Schwartz)
    (hcρ : HasCompactSupport (ρ : ℝ → ℂ)) (hρ : ∀ y, (ρ y).im = 0)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 4 χ)
    (a₀ c₀ : TimeInterval T) (ha₀ : 0 < (a₀ : ℝ)) (hac₀ : (a₀ : ℝ) ≤ c₀)
    {h θ l r : ℝ} (hh : 0 < h) (hlr : l ≤ r)
    (hl : χ l = 0) (hr : χ r = 0) (hdl : deriv χ l = 0) (hdr : deriv χ r = 0) :
    let a := (s : ℝ) + (a₀ : ℝ)
    let c := (s : ℝ) + (c₀ : ℝ)
    let hac : a ≤ c := add_le_add (le_refl _) hac₀
    let b := physicalKSHeightWeight φ₀ hφ h θ
    let Δ := physicalKSHeightGap φ₀ hφ h
    let U := physicalKSHeightSlope φ₀ hφ
    let κ := centeredLinearizedHeightKernel ρ
    let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P κ
    let W := fun t x => χ x * V t x
    let Y := fun t x => Real.exp (-b t x) * W t x
    let Q := fun t x => Real.exp (-b t x) * Y t x
    let A := fun t => deriv (b t)
    let z := fun t y => ((h1D1 (P (Set.projIcc 0 (T : ℝ) T.property (t-s)))) y).re
    let R := fun t x => χ x * centeredLinearizedHeightDriftError ρ (U t) (z t) x +
      linearizedHeightCutoffSource χ (V t) (U t) x
    let M := fun t x => (θ / 2) *
      (physicalKSHeightLinearTerm φ₀ hφ t x - physicalKSFootError φ₀ hφ h hac (t,x) +
        physicalKSFootGeometry φ₀ hφ h hac (t,x) + (deriv (Δ t) x)^2/2)
    (∫ t in a..c,
        (∫ x in l..r, -((deriv (deriv (Y t)) x + A t x ^ 2 * Y t x)^2) +
          (2 * A t x * deriv (Y t) x + deriv (A t) x * Y t x)^2 +
          deriv (Y t) x^2 - (A t x * Y t x)^2) +
        (∫ x in l..r, (deriv (U t) x / 2 - M t x) * (Y t x)^2) +
        (∫ x in l..r, Q t x * R t x)) =
      ∫ x in l..r, (Y c x)^2/2 - (Y a x)^2/2 := by
  dsimp only
  let a := (s : ℝ) + (a₀ : ℝ)
  let c := (s : ℝ) + (c₀ : ℝ)
  have hac : a ≤ c := add_le_add (le_refl _) hac₀
  have ha : 0 < a := add_pos_of_pos_of_nonneg hs a₀.property.1
  let rect := Icc a c ×ˢ Icc l r
  let b := physicalKSHeightWeight φ₀ hφ h θ
  let Δ := physicalKSHeightGap φ₀ hφ h
  let U := physicalKSHeightSlope φ₀ hφ
  let κ := centeredLinearizedHeightKernel ρ
  let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P κ
  let W := fun t x => χ x * V t x
  let Y := fun t x => Real.exp (-b t x) * W t x
  let Q := fun t x => Real.exp (-b t x) * Y t x
  let A := fun t => deriv (b t)
  let z := fun t y => ((h1D1 (P (Set.projIcc 0 (T : ℝ) T.property (t-s)))) y).re
  let R := fun t x => χ x * centeredLinearizedHeightDriftError ρ (U t) (z t) x +
    linearizedHeightCutoffSource χ (V t) (U t) x
  let M := fun t x => (θ / 2) *
    (physicalKSHeightLinearTerm φ₀ hφ t x - physicalKSFootError φ₀ hφ h hac (t,x) +
      physicalKSFootGeometry φ₀ hφ h hac (t,x) + (deriv (Δ t) x)^2/2)
  let S := fun t x => χ x * (linearizedHeightWeakRHS φ₀ hφ s T P (κ x) (t-s)).re
  let F := fun p : ℝ × ℝ => Q p.1 p.2 * S p.1 p.2 +
    (U p.1 p.2 * A p.1 p.2 - M p.1 p.2) * (Y p.1 p.2)^2
  obtain ⟨_, hU, hΔx, he, hec, hgeom⟩ := physicalKSHeightGap_rectangle_fields φ₀ hφ
    (c := l) (d := r) hh ha hac
  have hMs : BoundedMeasurableOnRect rect (Function.uncurry M) := by
    refine ((BoundedMeasurableOnRect.const (θ/2)).mul
      (((he.sub hec).add hgeom).add ((hΔx.mul hΔx).mul (BoundedMeasurableOnRect.const (1/2))))).congr ?_
    intro p hp
    dsimp only [M, Function.uncurry]
    ring
  have hAs : BoundedMeasurableOnRect rect (Function.uncurry A) := by
    refine ((BoundedMeasurableOnRect.const (θ / 2)).mul hΔx).congr ?_
    intro p hp
    change (θ / 2) * deriv (Δ p.1) p.2 = deriv (fun x => (θ / 2) * Δ p.1 x) p.2
    exact (deriv_const_mul_field (v := Δ p.1) (x := p.2) (θ/2)).symm
  let δ := timeNNReal a₀
  have hδ : 0 < δ := ha₀
  obtain ⟨hV, hRHS⟩ := hP.regularized_kernel_joint_continuity φ₀ hφ s T δ hs hδ
    a₀.property.2 P₀ P ρ hcρ hρ hlr
  have hsub : rect ⊆ Icc ((s : ℝ) + (δ : ℝ)) ((s : ℝ) + (T : ℝ)) ×ˢ Icc l r :=
    fun p hp => ⟨⟨hp.1.1, hp.1.2.trans (add_le_add (le_refl _) c₀.property.2)⟩, hp.2⟩
  have hχc : Continuous (fun p : ℝ × ℝ => χ p.2) := hχ.continuous.comp continuous_snd
  have hWs : ContinuousOn (Function.uncurry W) rect := hχc.continuousOn.mul (hV.mono hsub)
  have hSs : ContinuousOn (Function.uncurry S) rect := hχc.continuousOn.mul (hRHS.mono hsub)
  have hPos : rect ⊆ Ioi (0 : ℝ) ×ˢ univ := fun _ p => ⟨ha.trans_le p.1.1, mem_univ _⟩
  have hbs : ContinuousOn (Function.uncurry b) rect := continuousOn_const.mul
    ((physicalKSHeightGap_continuousOn_positive φ₀ hφ hh).mono hPos)
  have hExp : ContinuousOn (fun p : ℝ × ℝ => Real.exp (-b p.1 p.2)) rect :=
    Real.continuous_exp.comp_continuousOn hbs.neg
  have hYs : ContinuousOn (Function.uncurry Y) rect := hExp.mul hWs
  have hss (G : ℝ × ℝ → ℝ) (hG : ContinuousOn G rect) : BoundedMeasurableOnRect rect G :=
    boundedMeasurableOnRect_of_continuousOn hac hlr G hG
  have hF : BoundedMeasurableOnRect rect F :=
    ((hss _ (hExp.mul hYs)).mul (hss _ hSs)).add
      (((hU.mul hAs).sub hMs).mul ((hss _ hYs).mul (hss _ hYs)) |>.congr
        (fun p _ => by dsimp only [Function.uncurry]; ring))
  have hFi : Integrable F ((volume.restrict (Ioc a c)).prod (volume.restrict (Ioc l r))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hF.integrableOn (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  apply linearizedHeight_rectangle_trace_from_slices hac hlr F _ _ hFi
  · filter_upwards [hP.regularized_cutoff_time_trace φ₀ hφ s T hs P₀ P ρ χ a₀ c₀ hac₀
      (θ := θ) hh] with x hx
    exact hx.2
  · filter_upwards [hP.regularized_cutoff_space_pairing φ₀ hφ s T hs P₀ P ρ hcρ χ hχ
      a₀ c₀ hac₀ (θ := θ) hh hlr hl hr hdl hdr] with t ht
    intro htI
    have hslice := hF.intervalIntegrable_slice hlr (fun x hx => ⟨⟨htI.1.le, htI.2.le⟩, hx⟩)
    have hPair := ht htI hslice
    refine hPair.trans ?_
    congr 1
    apply intervalIntegral.integral_congr
    intro x _
    let v : TimeInterval T := ⟨t-s, by linarith only [htI.1, a₀.property.1],
      by linarith only [htI.2, c₀.property.2]⟩
    have htime : (s : ℝ) + (v : ℝ) = t := add_sub_cancel (s : ℝ) t
    have hproj : Set.projIcc 0 (T : ℝ) T.property (t-s) = v :=
      Set.projIcc_of_mem (a := (0 : ℝ)) (b := (T : ℝ)) T.property v.property
    have hCut := hP.regularized_cutoff_RHS φ₀ hφ s T hs P₀ P ρ hcρ hρ χ hχ v x
    dsimp only at hCut
    rw [htime] at hCut
    change Q t x * (S t x - ((-iteratedDeriv 4 (W t) x - iteratedDeriv 2 (W t) x) -
      U t x * deriv (W t) x)) = Q t x * R t x
    have hsEval : S t x = χ x * (linearizedHeightWeakRHS φ₀ hφ s T P (κ x) v).re := rfl
    have hzEval : z t = fun y => ((h1D1 (P v)) y).re :=
      congrArg (fun q : TimeInterval T => fun y => ((h1D1 (P q)) y).re) hproj
    rw [hsEval, hCut]
    dsimp only [R]
    rw [hzEval]
    ring


end KS.Stability
