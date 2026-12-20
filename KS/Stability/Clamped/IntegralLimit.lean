import KS.Stability.Clamped.Approximation
open Set Filter MeasureTheory Metric
open scoped NNReal ContDiff Topology
namespace KS.Stability
variable {T : ℝ≥0}

theorem uniform_interval_integrals {ι : Type*} (L : Filter ι) [L.NeBot]
    (F : ι → TimeInterval T → ℝ) (G : TimeInterval T → ℝ)
    (hF : ∀ i,Continuous (F i)) (H : TendstoUniformly F G L) :
    Continuous G ∧ ∀ t : TimeInterval T,
      Tendsto (fun i => ∫ r in (0:ℝ)..t.val,F i (projIcc 0 T.val T.property r)) L
        (𝓝 (∫ r in (0:ℝ)..t.val,G (projIcc 0 T.val T.property r))) := by
  let θ := projIcc 0 T.val T.property
  have hc : Continuous G := H.continuous (Eventually.of_forall hF).frequently
  refine ⟨hc,fun t => Metric.tendsto_nhds.mpr (fun ε hε => ?_)⟩
  let δ := ε/(t.val+1)
  have hδ : 0 < δ := div_pos hε (by linarith [t.property.1])
  filter_upwards [Metric.tendstoUniformly_iff.mp H δ hδ] with i hi
  rw [Real.dist_eq,← intervalIntegral.integral_sub (f := fun r => F i (projIcc 0 T.val T.property r)) (g := fun r => G (projIcc 0 T.val T.property r))
    (((hF i).comp continuous_projIcc).intervalIntegrable ..)
    ((hc.comp continuous_projIcc).intervalIntegrable ..)]
  have he (r : ℝ) (_ : r ∈ uIoc (0:ℝ) t.val) : ‖F i (θ r)-G (θ r)‖ ≤ δ :=
    (by simpa only [Real.dist_eq,Real.norm_eq_abs,abs_sub_comm] using (hi (θ r)).le)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const he
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg t.property.1] at h
  refine h.trans_lt ?_
  have h' := (div_mul_cancel₀ ε (by linarith [t.property.1] : t.val+1 ≠ 0))
  change δ*t.val < ε
  change δ*(t.val+1)=ε at h'; linarith

end KS.Stability