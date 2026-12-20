import KS.Stability.Estimates.StrongWeakPairing
import KS.Stability.Estimates.PairedPathSlab
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- Fixed-window moving-cutoff contribution. Strong differentiation of the
fixed child slice is enough; the opposite path needs only weak continuity. -/
theorem wall_cost_limit (U V D : ℝ → CellL2) (M : ℝ → CellL2 →L[ℝ] CellL2)
    (a b B : ℝ) (hab : a≤b) (bound : ℝ → ℝ)
    (hB : ∀ r,‖V r‖≤B) (hb : IntegrableOn bound (Ioc a b))
    (hV : ∀ q : CellL2,Continuous (fun t => inner ℝ q (V t)))
    (hM : ∀ᶠ h : ℝ in 𝓝[>] 0,AEStronglyMeasurable
      (fun r => inner ℝ (h⁻¹ • ((M (r+h)-M r) (U r))) (V (r+h))) (volume.restrict (Ioc a b)))
    (hbound : ∀ᶠ h : ℝ in 𝓝[>] 0,∀ᵐ r ∂volume.restrict (Ioc a b),
       ‖h⁻¹ • ((M (r+h)-M r) (U r))‖≤bound r)
    (hder : ∀ᵐ r ∂volume.restrict (Ioc a b),Tendsto
      (fun h : ℝ => h⁻¹ • ((M (r+h)-M r) (U r))) (𝓝[>] 0) (𝓝 (D r))) :
    Tendsto (fun h : ℝ => h⁻¹*(∫ r in a..b,inner ℝ ((M (r+h)-M r) (U r)) (V (r+h))))
      (𝓝[>] 0) (𝓝 (∫ r in a..b,inner ℝ (D r) (V r))) := by
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  have lim := tendsto_integral_filter_of_dominated_convergence (μ := μ) (fun r => bound r*B) hM
    (by
      filter_upwards [hbound] with h hh
      filter_upwards [hh] with r hr
      exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
        (mul_le_mul hr (hB _) (norm_nonneg _) ((norm_nonneg _).trans hr)))
    (hb.mul_const B)
    (f := fun r => inner ℝ (D r) (V r)) (by
      filter_upwards [hder] with r hr
      apply strong_weak_pairing B hr _ (Eventually.of_forall fun h => hB (r+h))
      intro q
      have K : Tendsto (fun h : ℝ => r+h) (𝓝[>] 0) (𝓝 r) := by
        have H0 : Tendsto (fun h : ℝ => r+h) (𝓝 0) (𝓝 (r+0)) := tendsto_const_nhds.add tendsto_id
        simpa only [add_zero] using H0.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
      exact ((hV q).tendsto r).comp K)
  rw [intervalIntegral.integral_of_le hab]
  refine lim.congr (fun h => ?_)
  rw [intervalIntegral.integral_of_le hab,← integral_const_mul]
  apply integral_congr_ae; apply Eventually.of_forall; intro r
  exact real_inner_smul_left _ _ _
end KS.Stability