import KS.Stability.PhysicalSpace.ActualClampedWeakEvolution
open Set Filter MeasureTheory Metric
open scoped NNReal ContDiff Topology
namespace KS.Stability
variable {T : ℝ≥0}

theorem strong_initial_trace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (W : TimeInterval T → H) (f : H) (k : ℝ) (hi : W ⟨0,le_rfl,T.property⟩=f)
    (hB : ∀ t,‖W t‖ ≤ Real.sqrt (Real.exp (k*t.val)*‖f‖^2))
    (hw : Continuous (fun t => inner ℝ (W t) f)) :
    ContinuousAt W ⟨0,le_rfl,T.property⟩ := by
  let t₀ : TimeInterval T := ⟨0,le_rfl,T.property⟩
  let G := fun t : TimeInterval T => Real.exp (k*t.val)*‖f‖^2-2*inner ℝ (W t) f+‖f‖^2
  have hc : Continuous G := (((Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).mul
    continuous_const).sub (continuous_const.mul hw)).add continuous_const
  have h0 : G t₀=0 := by dsimp [G,t₀]; rw [hi,real_inner_self_eq_norm_sq]; simp; ring
  have hp (t : TimeInterval T) : ‖W t-f‖^2 ≤ G t := by
    have H := sq_le_sq₀ (norm_nonneg (W t)) (Real.sqrt_nonneg (Real.exp (k*t.val)*‖f‖^2))
    have HB := H.mpr (hB t)
    rw [Real.sq_sqrt (by positivity)] at HB
    rw [norm_sub_sq_real]; dsimp [G]; linarith only [HB]
  change Tendsto W (𝓝 t₀) (𝓝 (W t₀))
  rw [hi]; apply Metric.tendsto_nhds.mpr; intro ε hε
  have hsmall := hc.continuousAt (Iio_mem_nhds (by rw [h0]; positivity : G t₀ < ε^2))
  filter_upwards [hsmall] with t ht
  change G t < ε^2 at ht
  rw [dist_eq_norm]; nlinarith [hp t,norm_nonneg (W t-f)]

end KS.Stability