import KS.Stability.Estimates.ConservativeTimeTrace
import KS.Stability.Estimates.ConservativeJointJets
import KS.Stability.Estimates.ConservativeSlice
import KS.Stability.PhysicalSpace.LinearizedHeightEnergyRectangleTime

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal
namespace KS.Stability

/-- Two real endpoints and the exact convolved conservative flux on a finite
spatial rectangle, for every real L² initial slope. -/
theorem conservative_rectangle (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) (f : realL2Space) (ρ : Schwartz)
    (hc : HasCompactSupport (ρ : ℝ → ℂ)) (w : ℝ → ℝ) (hw : Continuous w)
    (a b : TimeInterval T) (ha : 0 < a.val) (hab : a.val ≤ b.val) {l r : ℝ} (hlr : l ≤ r) :
    let z := slopeU φ hφ s T f
    let τ := projIcc 0 T.val T.property
    let Y := fun v => conservative_convolution (z (τ v)) ρ
    let F := fun v => conservative_convolution
      (fun y => (physicalKSHeightSlope φ hφ ((s : ℝ)+(τ v).val) y : ℂ)*z (τ v) y) ρ
    let R := fun v x => -iteratedDeriv 4 (Y v) x-iteratedDeriv 2 (Y v) x-deriv (F v) x
    (∫ x in l..r, w x*((Y b.val x)^2-(Y a.val x)^2)/2) =
      ∫ v in a.val..b.val, ∫ x in l..r, w x*(Y v x*R v x) := by
  intro z τ Y F R
  let G := fun p : ℝ × ℝ => w p.2*(Y p.1 p.2*R p.1 p.2)
  let u := shiftedKSHeightSlope φ hφ s T
  have hz : z = slopeMap T u f.val z := (((conservative_operator φ hφ s T).choose_spec f).2 z).mpr rfl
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
    exact (hG.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  symm
  apply linearizedHeight_rectangle_trace_from_slices hab hlr G _ _ hi _ (.of_forall fun _ _ => rfl)
  apply Eventually.of_forall
  intro x
  have H := slope_test_energy T u z f.val hz (centeredLinearizedHeightKernel ρ x) a b hab
  have he (v : ℝ) := L2_conservative_test (z (τ v)) ρ x
  have hrhs (v : ℝ) := conservative_slice φ hφ s T hs z ρ hc x v
  change (∫ v in a.val..b.val, w x*(Y v x*R v x)) = _
  rw [intervalIntegral.integral_const_mul]
  have H' : (∫ v in a.val..b.val,Y v x*R v x) = ((Y b.val x)^2-(Y a.val x)^2)/2 := by
    convert H using 1
    · apply intervalIntegral.integral_congr
      intro v _
      exact congrArg₂ (· * ·) (he v).symm (hrhs v).symm
    · have htest (v : ℝ) : Y v x = (schwartzTestL2 (centeredLinearizedHeightKernel ρ x) (trajectoryExtend T z v)).re := (he v).symm
      rw [htest,htest]
  rw [H']
  ring

end KS.Stability