module

public import KS.Semigroup.EndpointContinuity
public import KS.Foundations.SchwartzTesting
import Mathlib.Tactic.NormNum

/-! # L¹ Schwartz testing and the continuous scalar kernel for the zero-order endpoint -/

@[expose] public section
noncomputable section
open MeasureTheory SchwartzMap FourierTransform Filter
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace KS

/-- The bilinear Schwartz pairing with actual L¹ classes, as a complex CLM in the L¹ argument. -/
def schwartzTestL1 (ψ : Schwartz) : L1 →L[ℂ] ℂ :=
  (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ ψ).comp
    (Lp.toTemperedDistributionCLM ℂ volume 1)

theorem integrable_schwartz_mul_L1 (ψ : Schwartz) (g : L1) :
    Integrable (fun x : ℝ => ψ x * g x) volume :=
  (MeasureTheory.L1.integrable_coeFn g).bdd_mul ψ.continuous.aestronglyMeasurable
    (Eventually.of_forall (SchwartzMap.norm_le_seminorm ℝ ψ))

theorem schwartzTestL1_apply_distribution (ψ : Schwartz) (g : L1) :
    schwartzTestL1 ψ g = (g : 𝓢'(ℝ, ℂ)) ψ :=
  rfl

theorem schwartzTestL1_apply (ψ : Schwartz) (g : L1) :
    schwartzTestL1 ψ g = ∫ x : ℝ, ψ x * g x := by
  rw [schwartzTestL1_apply_distribution, Lp.toTemperedDistribution_apply]
  simp only [smul_eq_mul]

/-- Only the scalar test uses the zero-time multiplier for nonpositive lag. -/
def heightScalarFrequencyIntegrand (ψ : Schwartz) (g : L1) (r ω : ℝ) : ℂ :=
  (𝓕⁻ ψ : Schwartz) ω * (frequencyMultiplier 0 r.toNNReal ω * fourierL1 g ω)

theorem continuous_heightScalarFrequencyIntegrand (ψ : Schwartz) (g : L1) (r : ℝ) :
    Continuous (heightScalarFrequencyIntegrand ψ g r) := by
  unfold heightScalarFrequencyIntegrand
  exact (𝓕⁻ ψ : Schwartz).continuous.mul
    ((continuous_frequencyMultiplier 0 r.toNNReal).mul (fourierL1 g).continuous)

theorem norm_heightScalarFrequencyIntegrand_le (ψ : Schwartz) (g : L1) (r ω : ℝ)
    {M N : ℝ} (hr : (r.toNNReal : ℝ) ≤ M) (hg : ‖g‖ ≤ N) :
    ‖heightScalarFrequencyIntegrand ψ g r ω‖ ≤
      Real.exp ((1 / 4 : ℝ) * M) * N * ‖(𝓕⁻ ψ : Schwartz) ω‖ := by
  have hm : ‖frequencyMultiplier 0 r.toNNReal ω‖ ≤ Real.exp ((1 / 4 : ℝ) * M) := by
    refine (norm_frequencyMultiplier_le 0 r.toNNReal ω).trans ?_
    rw [sub_zero, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left hr (by norm_num)
  have hdata := (norm_fourierL1_apply_le g ω).trans hg
  calc
    ‖heightScalarFrequencyIntegrand ψ g r ω‖ =
        (‖frequencyMultiplier 0 r.toNNReal ω‖ * ‖fourierL1 g ω‖) * ‖(𝓕⁻ ψ : Schwartz) ω‖ := by
      rw [heightScalarFrequencyIntegrand, norm_mul, norm_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul hm hdata (norm_nonneg _) (Real.exp_nonneg _)) (norm_nonneg _)

theorem integrable_heightScalarFrequencyIntegrand (ψ : Schwartz) (g : L1) (r : ℝ) :
    Integrable (heightScalarFrequencyIntegrand ψ g r) volume := by
  have hbound : Integrable (fun ω : ℝ =>
      Real.exp ((1 / 4 : ℝ) * (r.toNNReal : ℝ)) * ‖g‖ * ‖(𝓕⁻ ψ : Schwartz) ω‖) volume :=
    ((𝓕⁻ ψ : Schwartz).integrable (μ := volume)).norm.const_mul _
  exact hbound.mono' (continuous_heightScalarFrequencyIntegrand ψ g r).aestronglyMeasurable
    (Eventually.of_forall fun ω => norm_heightScalarFrequencyIntegrand_le ψ g r ω le_rfl le_rfl)

def heightScalarKernel (ψ : Schwartz) (r : ℝ) (g : L1) : ℂ :=
  ∫ ω : ℝ, heightScalarFrequencyIntegrand ψ g r ω

theorem heightScalarKernel_of_pos (ψ : Schwartz) (r : ℝ) (g : L1) (hr : 0 < r) :
    heightScalarKernel ψ r g =
      schwartzTestL2 ψ
        (endpoint0 0 (positiveTimeOfReal ⟨r, hr⟩).val (positiveTimeOfReal ⟨r, hr⟩).property g) := by
  let lag := positiveTimeOfReal ⟨r, hr⟩
  have hlag : r.toNNReal = lag.val := Real.toNNReal_of_nonneg hr.le
  calc
    heightScalarKernel ψ r g =
        ∫ ω : ℝ, (𝓕⁻ ψ : Schwartz) ω * fourierL2 (endpoint0 0 lag.val lag.property g) ω := by
      rw [heightScalarKernel]
      apply integral_congr_ae
      filter_upwards [coeFn_fourierL2_endpoint0 0 lag.val lag.property g] with ω hω
      rw [heightScalarFrequencyIntegrand, hlag, hω]
    _ = _ := by
      rw [schwartzTestL2_apply]
      simpa only [LinearIsometryEquiv.symm_apply_apply] using
        (integral_schwartz_mul_fourierInvL2 (fourierL2 (endpoint0 0 lag.val lag.property g)) ψ).symm

theorem heightScalarKernel_zero (ψ : Schwartz) (g : L1) :
    heightScalarKernel ψ 0 g = schwartzTestL1 ψ g := by
  rw [heightScalarKernel, schwartzTestL1_apply]
  simpa only [heightScalarFrequencyIntegrand, Real.toNNReal_zero, frequencyMultiplier_zero, one_mul,
    fourier_fourierInv_eq] using integral_schwartz_mul_fourierL1 g (𝓕⁻ ψ)

theorem continuous_heightScalarKernel (ψ : Schwartz) :
    Continuous (fun p : ℝ × L1 => heightScalarKernel ψ p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have htime : Continuous (fun q : ℝ × L1 => q.1.toNNReal) :=
    continuous_real_toNNReal.comp continuous_fst
  have hnorm : Continuous (fun q : ℝ × L1 => ‖q.2‖) := continuous_snd.norm
  let M := (p.1.toNNReal : ℝ) + 1
  let N := ‖p.2‖ + 1
  have htimeNear : ∀ᶠ q in 𝓝 p, (q.1.toNNReal : ℝ) < M :=
    ((NNReal.continuous_coe.comp htime).tendsto p).eventually (eventually_lt_nhds (lt_add_one _))
  have hnormNear : ∀ᶠ q in 𝓝 p, ‖q.2‖ < N :=
    (hnorm.tendsto p).eventually (eventually_lt_nhds (lt_add_one _))
  have hbound : Integrable (fun ω : ℝ =>
      Real.exp ((1 / 4 : ℝ) * M) * N * ‖(𝓕⁻ ψ : Schwartz) ω‖) volume :=
    ((𝓕⁻ ψ : Schwartz).integrable (μ := volume)).norm.const_mul _
  unfold heightScalarKernel
  refine MeasureTheory.continuousAt_of_dominated
    (Eventually.of_forall fun q : ℝ × L1 =>
      (integrable_heightScalarFrequencyIntegrand ψ q.2 q.1).aestronglyMeasurable) ?_ hbound ?_
  · filter_upwards [htimeNear, hnormNear] with q hq hg
    exact Eventually.of_forall fun ω => norm_heightScalarFrequencyIntegrand_le ψ q.2 q.1 ω hq.le hg.le
  · refine Eventually.of_forall fun ω => ?_
    have hfreq := (continuous_frequencyMultiplier_time 0 ω).comp htime
    have hfourier : Continuous (fun q : ℝ × L1 => fourierL1 q.2 ω) :=
      (BoundedContinuousFunction.evalCLM ℂ ω).continuous.comp (fourierL1.continuous.comp continuous_snd)
    change ContinuousAt (fun q : ℝ × L1 =>
      (𝓕⁻ ψ : Schwartz) ω * (frequencyMultiplier 0 q.1.toNNReal ω * fourierL1 q.2 ω)) p
    exact (continuous_const.mul (hfreq.mul hfourier)).continuousAt

end KS
