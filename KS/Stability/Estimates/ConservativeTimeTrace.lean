import KS.Stability.Estimates.ConservativeRegularizedPDE

open MeasureTheory Set SchwartzMap
open scoped NNReal
namespace KS.Stability

/-- Scalar energy between arbitrary elapsed endpoints of a conservative
Schwartz test. The test and drift are evaluated on the same true path. -/
theorem slope_test_energy (T : ℝ≥0) (u z : Trajectory T) (f : L2)
    (hz : z = slopeMap T u f z) (ψ : Schwartz) (a b : TimeInterval T) (hab : a.val ≤ b.val) :
    let E := fun v => (schwartzTestL2 ψ (trajectoryExtend T z v)).re
    let V := fun v => (schwartzTestL2 (schwartzLinear 0 ψ) (trajectoryExtend T z v) +
      schwartzTestL1 (SchwartzMap.derivCLM ℂ ℂ ψ) (heightSourceExtend T (linearizedHeightSource T u z) v)).re
    (∫ v in a.val..b.val, E v*V v) = ((E b.val)^2-(E a.val)^2)/2 := by
  intro E V
  let Q := fun v => schwartzTestL2 (schwartzLinear 0 ψ) (trajectoryExtend T z v) +
    schwartzTestL1 (SchwartzMap.derivCLM ℂ ℂ ψ) (heightSourceExtend T (linearizedHeightSource T u z) v)
  have hc : Continuous Q := ((schwartzTestL2 _).continuous.comp (continuous_trajectoryExtend ..)).add
    ((schwartzTestL1 _).continuous.comp (heightSourceExtend T _).continuous)
  have hV : Continuous V := Complex.continuous_re.comp hc
  let G := fun v : ℝ => (schwartzTestL2 ψ f).re + ∫ r in (0:ℝ)..v, V r
  have he (v : ℝ) (hv : v ∈ Icc 0 T.val) : E v = G v := by
    have H := congrArg Complex.re (conservative_weak T u z f hz ψ ⟨v,hv⟩)
    change (schwartzTestL2 ψ (z ⟨v,hv⟩)-schwartzTestL2 ψ f).re = (∫ r in (0:ℝ)..v, Q r).re at H
    rw [Complex.sub_re] at H
    have he := Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) (0:ℝ) v)
    change (∫ r in (0:ℝ)..v, V r) = (∫ r in (0:ℝ)..v, Q r).re at he
    dsimp only [E,G]
    rw [trajectoryExtend_of_mem T z v hv]
    linarith only [H,he]
  have hG (t : ℝ) : HasDerivAt G (V t) t := (intervalIntegral.integral_hasDerivAt_right
    (hV.intervalIntegrable (μ := volume) (0:ℝ) t)
    (hV.stronglyMeasurableAtFilter volume _) hV.continuousAt).const_add _
  have hD (t : ℝ) : HasDerivAt (fun r => (G r)^2/2) (G t*V t) t := by
    convert ((hG t).pow 2).div_const 2 using 1; ring
  have hg : Continuous G := continuous_iff_continuousAt.mpr fun t => (hG t).continuousAt
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a.val) (b := b.val)
    (fun t _ => hD t) ((hg.mul hV).intervalIntegrable _ _)
  rw [he b.val b.property,he a.val a.property]
  calc
    _ = ∫ v in a.val..b.val, G v*V v := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le hab] at hv
      change E v*V v = G v*V v
      rw [he v ⟨a.property.1.trans hv.1,hv.2.trans b.property.2⟩]
    _ = _ := by rw [H]; ring

end KS.Stability
