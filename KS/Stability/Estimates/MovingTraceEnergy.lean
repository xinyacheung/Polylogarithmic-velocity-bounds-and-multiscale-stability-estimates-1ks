import KS.Stability.PhysicalSpace.HeightWeightAllLineBounds
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Filter Set
open scoped Topology NNReal

namespace KS.Stability

/-- Continuity with a bounded pointwise-continuous multiplier and a moving L¹ density. -/
theorem moving_integral {Ω S : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [TopologicalSpace S] [FirstCountableTopology S]
    (c : S → Ω → ℝ) (K : ℝ) (hm : ∀ t, Measurable (c t))
    (hb : ∀ t x, |c t x| ≤ K) (hc : ∀ x, Continuous (fun t => c t x))
    (f : C(S,Lp ℝ 1 μ)) :
    Continuous (fun t => ∫ x, c t x * f t x ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hi (s y : S) : Integrable (fun x => c s x * f y x) μ :=
    (L1.integrable_coeFn (f y)).bdd_mul (hm s).aestronglyMeasurable
      (Eventually.of_forall (hb s))
  have hfixed : Tendsto (fun s => ∫ x, c s x * f t x ∂μ) (𝓝 t)
      (𝓝 (∫ x, c t x * f t x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => K*‖f t x‖)
    · exact Eventually.of_forall (fun s => (hi s t).aestronglyMeasurable)
    · exact Eventually.of_forall fun s => Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hb s x) (norm_nonneg _)
    · exact (L1.integrable_coeFn (f t)).norm.const_mul K
    · exact Eventually.of_forall fun x => ((hc x).tendsto t).mul_const _
  let D := fun s => (∫ x, c s x * f s x ∂μ) - ∫ x, c s x * f t x ∂μ
  have hD (s : S) : ‖D s‖ ≤ K * dist (f s) (f t) := by
    rw [L1.dist_eq_integral_dist, ← integral_const_mul]
    dsimp only [D]
    rw [← integral_sub (hi s s) (hi s t)]
    apply norm_integral_le_of_norm_le
    · exact ((L1.integrable_coeFn (f s)).sub (L1.integrable_coeFn (f t))).norm.const_mul K
    · apply Eventually.of_forall
      intro x
      rw [← mul_sub, norm_mul, dist_eq_norm]
      exact mul_le_mul_of_nonneg_right (hb s x) (norm_nonneg _)
  have hd : Tendsto (fun s => K*dist (f s) (f t)) (𝓝 t) (𝓝 0) := by
    simpa using ((f.continuous.tendsto t).dist (tendsto_const_nhds (x := f t))).const_mul K
  have hzero : Tendsto D (𝓝 t) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hD hd)
  have H := hzero.add hfixed
  simpa only [ContinuousAt,D,sub_add_cancel,zero_add] using H


private theorem continuous_apply_twice {X E G : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (M : E →L[ℝ] E →L[ℝ] G) {f : X → E} (hf : Continuous f) :
    Continuous (fun t => M (f t) (f t)) :=
  M.continuous₂.comp (hf.prodMk hf)

/-- Continuity of the weighted unmollified trace through elapsed time zero on
a window starting at positive physical time. The trajectory needs only C(H¹). -/
theorem physical_trace_time_continuous (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0) (hs : 0 < s)
    (P : C(TimeInterval T,H1)) {h θ : ℝ} (hh : 0 < h) :
    Continuous (fun t : TimeInterval T => ∫ x,
      (Real.exp (-physicalKSHeightWeight φ₀ hφ h θ ((s : ℝ)+t) x) *
        (h1Representative (P t) x).re)^2/2) := by
  let τ := fun t : TimeInterval T => (s : ℝ)+(t : ℝ)
  let b := fun t : TimeInterval T => physicalKSHeightWeight φ₀ hφ h θ (τ t)
  let c := fun t x => Real.exp (-b t x)^2/2
  have hac : (s : ℝ) ≤ s+(T : ℝ) := le_add_of_nonneg_right T.property
  have ht (t : TimeInterval T) : τ t ∈ Icc (s : ℝ) (s+(T : ℝ)) :=
    ⟨le_add_of_nonneg_right t.property.1,add_le_add (le_refl _) t.property.2⟩
  obtain ⟨B,_,hB⟩ := physicalKSHeightWeight_all_line_bounds φ₀ hφ (θ := θ) hh hs hac
  obtain ⟨J,hJ⟩ := physicalKSHeightGap_uniform_time_lipschitz φ₀ hφ hh hs hac
  have hm (t : TimeInterval T) : Measurable (c t) := by
    obtain ⟨_,hb,_⟩ := physicalKSHeightWeight_first_weak_derivative φ₀ hφ (θ := θ) hh
      (lt_of_lt_of_le (show 0 < (s : ℝ) from hs) (ht t).1)
    exact ((Real.continuous_exp.measurable.comp hb.continuous.measurable.neg).pow_const 2).div_const 2
  have hcap (t : TimeInterval T) (x : ℝ) : |c t x| ≤ Real.exp B^2/2 := by
    change |Real.exp (-b t x)^2/2| ≤ _
    rw [abs_of_nonneg (by positivity)]
    have hbx : -b t x ≤ B := (neg_le_abs _).trans (hB _ (ht t) x).1
    gcongr
  have hc (x : ℝ) : Continuous (fun t => c t x) := by
    have hτ : Continuous τ := continuous_const.add continuous_subtype_val
    have hgap := (hJ x).continuousOn.comp_continuous hτ ht
    have hb : Continuous (fun t => b t x) := continuous_const.mul hgap
    exact ((Real.continuous_exp.comp hb.neg).pow 2).div_const 2
  let R := Complex.reCLM.compLpL 2 (volume : Measure ℝ)
  let f : C(TimeInterval T,Lp ℝ 2 (volume : Measure ℝ)) :=
    ⟨fun t => R (h1ToL2 (P t)), R.continuous.comp (h1ToL2.continuous.comp P.continuous)⟩
  let A := ContinuousLinearMap.mul ℝ ℝ
  let M := A.holderL (volume : Measure ℝ) 2 2 1
  let F : C(TimeInterval T,Lp ℝ 1 (volume : Measure ℝ)) :=
    ⟨fun t => M (f t) (f t), continuous_apply_twice M f.continuous⟩
  have H := moving_integral volume c _ hm hcap hc F
  convert H using 1
  funext t
  apply integral_congr_ae
  filter_upwards [A.coeFn_holder (r := 1) (f t) (f t),Complex.reCLM.coeFn_compLpL (p := 2)
    (h1ToL2 (P t)), h1Representative_ae (P t)] with x hx hfx hrep
  change F t x = f t x * f t x at hx
  change f t x = (h1ToL2 (P t) x).re at hfx
  rw [hx,hfx,hrep]
  dsimp only [c,b,τ]
  ring


end KS.Stability
