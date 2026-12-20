import KS.Stability.PhysicalSpace.LayerSpatialConjugation
import KS.Stability.PhysicalSpace.LinearizedHeightCutoffErrorWindow
import KS.Stability.Estimates.CutoffTraceConvergence

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology BigOperators

namespace KS.Stability

/-- All layers have nonnegative height loss. The exponential of the sum
therefore has norm at most one without a factor for the number of layers. -/
theorem physicalKSLayerWeight_nonneg {k : ℕ} (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (h θ : Fin k → ℝ)
    (hh : ∀ j, 0 < h j) (hθ : ∀ j, 0 ≤ θ j) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 ≤ ∑ j, physicalKSHeightWeight φ hφ (h j) (θ j) t x := by
  apply Finset.sum_nonneg
  intro j _
  change 0 ≤ (θ j/2)*physicalKSHeightGap φ hφ (h j) t x
  obtain ⟨L,_,hL⟩ := physicalKSHeight_space_lipschitz_on φ hφ ht (le_refl t)
  exact mul_nonneg (div_nonneg (hθ j) (by norm_num))
    (twoFootEnvelope_gap_bound (hh j) (hL t ⟨le_rfl,le_rfl⟩) x).1

/-- A bounded joint positive layer weight preserves the unweighted
absolute cutoff-source estimate. -/
theorem weighted_integrable_abs_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (g w : Ω → ℝ) (hg : Integrable g μ) (hw : Measurable w)
    (hcap : ∀ᵐ p ∂μ, |w p| ≤ 1) :
    Integrable (fun p => w p*g p) μ ∧ (∫ p, |w p*g p| ∂μ) ≤ ∫ p, |g p| ∂μ := by
  have hi := hg.bdd_mul hw.aestronglyMeasurable (c := 1)
    (hcap.mono fun _ hx => by simpa only [Real.norm_eq_abs] using hx)
  exact ⟨hi,integral_mono_ae hi.abs hg.abs (hcap.mono fun p hp => by
    change |w p * g p| ≤ |g p|
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans_eq (one_mul _))⟩

/-- For the fixed-kernel cutoff, the actual endpoints converge for the
joint physical weight. The kernel is not changed in this limit. -/
theorem IsPhysicalLinearizedHeight.regularized_layer_cutoff_trace_tendsto {k : ℕ}
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (s T : ℝ≥0) (hs : 0 < s)
    (P₀ : H1) (P : C(TimeInterval T,H1))
    (hP : IsPhysicalLinearizedHeight φ hφ s T P₀ P) (ρ : Schwartz)
    (hcρ : HasCompactSupport (ρ : ℝ → ℂ)) (hρ : ∀ x, (ρ x).im = 0)
    (t : TimeInterval T) (h θ : Fin k → ℝ) (hh : ∀ j, 0 < h j) (hθ : ∀ j, 0 ≤ θ j) :
    let a := (s : ℝ)+(t : ℝ)
    let B := fun x => ∑ j, physicalKSHeightWeight φ hφ (h j) (θ j) a x
    let V := linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ) a
    Tendsto (fun n : ℕ => let R := (n : ℝ)+1
      ∫ x in -(3*R)..3*R, (Real.exp (-B x)*(physicalLinearizedHeightCutoff R x*V x))^2/2)
      atTop (𝓝 (∫ x, (Real.exp (-B x)*V x)^2/2)) := by
  dsimp only
  let a := (s : ℝ)+(t : ℝ)
  let B := fun x => ∑ j, physicalKSHeightWeight φ hφ (h j) (θ j) a x
  let V := linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ) a
  have ht : 0 < a := add_pos_of_pos_of_nonneg hs t.property.1
  have hB := (physicalKSLayerWeight_spatial φ hφ h θ hh ht).1.continuous.measurable
  obtain ⟨_,_,hi⟩ := hP.regularized_jet_sq_integral φ hφ s T P₀ P ρ hcρ hρ 0
  have hV : Integrable (fun x => (V x)^2) volume := by simpa only [iteratedDeriv_zero] using (hi t).1
  let g := fun x => (Real.exp (-B x)*V x)^2/2
  have hg := weighted_trace_integrable_on_window B V 0 hB
    (fun x => neg_nonpos.mpr (physicalKSLayerWeight_nonneg φ hφ h θ hh hθ ht x)) hV
  refine (physical_rectangle_trace g hg).congr (fun n => ?_)
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only [g]
  ring


end KS.Stability