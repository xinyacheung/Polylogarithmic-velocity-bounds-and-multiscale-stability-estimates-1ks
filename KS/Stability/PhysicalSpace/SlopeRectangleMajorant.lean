import KS.Stability.Estimates.ConservativeRectangle
open Set MeasureTheory SchwartzMap
open scoped NNReal
namespace KS.Stability

/-- Integrate a spatial energy-production bound on the same true conservative
rectangle. Joint regularity supplies time integrability for the tested density. -/
theorem slope_rectangle_majorant (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) (f : realL2Space) (ρ : Schwartz)
    (hc : HasCompactSupport (ρ : ℝ → ℂ)) (w : ℝ → ℝ) (hw : Continuous w)
    (a b : TimeInterval T) (ha : 0 < a.val) (hab : a.val ≤ b.val) {l r : ℝ} (hlr : l ≤ r)
    (M : ℝ → ℝ) (hM : Continuous M) :
    let z := slopeU φ hφ s T f
    let τ := projIcc 0 T.val T.property
    let Y := fun v => conservative_convolution (z (τ v)) ρ
    let F := fun v => conservative_convolution
      (fun y => (physicalKSHeightSlope φ hφ ((s : ℝ)+(τ v).val) y : ℂ)*z (τ v) y) ρ
    let R := fun v x => -iteratedDeriv 4 (Y v) x-iteratedDeriv 2 (Y v) x-deriv (F v) x
    (∀ v ∈ Icc a.val b.val, (∫ x in l..r, w x*(Y v x*R v x)) ≤ M v) →
    (∫ x in l..r, w x*((Y b.val x)^2-(Y a.val x)^2)/2) ≤ ∫ v in a.val..b.val, M v := by
  intro z τ Y F R H
  let G := fun p : ℝ × ℝ => w p.2*(Y p.1 p.2*R p.1 p.2)
  have J := actual_conservative_jets φ hφ s T (timeNNReal a) hs ha a.property.2 f ρ hc hlr
  let rect := Icc a.val b.val ×ˢ Icc l r
  have sub : rect ⊆ Icc (timeNNReal a).val T.val ×ˢ Icc l r := prod_mono (Icc_subset_Icc_right b.property.2) Subset.rfl
  have hY : ContinuousOn (fun p : ℝ × ℝ => Y p.1 p.2) rect := (J 0).1.mono sub
  have hF : ContinuousOn (fun p : ℝ × ℝ => deriv (F p.1) p.2) rect := by
    simpa only [iteratedDeriv_one] using (J 1).2.mono sub
  have hG : ContinuousOn G rect := (hw.comp continuous_snd).continuousOn.mul
    (hY.mul ((((J 4).1.mono sub).neg.sub ((J 2).1.mono sub)).sub hF))
  have hi : Integrable G ((volume.restrict (Ioc a.val b.val)).prod (volume.restrict (Ioc l r))) := by
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact (hG.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hit : IntervalIntegrable (fun v => ∫ x in l..r, G (v,x)) volume a.val b.val := by
    simp_rw [intervalIntegral.integral_of_le hlr]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hi.integral_prod_left
  exact (conservative_rectangle φ hφ s T hs f ρ hc w hw a b ha hab hlr).le.trans
    (intervalIntegral.integral_mono_on hab hit (hM.intervalIntegrable _ _) H)

end KS.Stability
