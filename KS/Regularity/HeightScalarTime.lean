module

public import KS.MildSolutions.HeightScalarKernel
public import KS.Semigroup.LinearTimeTesting
import Mathlib.Tactic.Ring

/-! # Positive-lag differentiation and the closed-interval scalar identity -/

@[expose] public section
noncomputable section
open MeasureTheory SchwartzMap FourierTransform Filter
open scoped NNReal Topology

namespace KS

theorem hasDerivAt_heightScalarFrequencyIntegrand (ψ : Schwartz) (g : L1)
    (r ω : ℝ) (hr : 0 < r) :
    HasDerivAt (fun x => heightScalarFrequencyIntegrand ψ g x ω)
      (heightScalarFrequencyIntegrand (schwartzLinear 0 ψ) g r ω) r := by
  let rate : ℝ := -linearSymbol 0 (2 * Real.pi * ω)
  have hfreq (x : ℝ) (hx : 0 ≤ x) :
      frequencyMultiplier 0 x.toNNReal ω = (Real.exp (rate * x) : ℂ) := by
    rw [frequencyMultiplier_eq_exp_symbol, Real.coe_toNNReal _ hx]
    exact congrArg (fun a : ℝ => (Real.exp a : ℂ)) (by
      dsimp [rate]
      ring)
  have hreal : HasDerivAt (fun x : ℝ => Real.exp (rate * x)) (Real.exp (rate * r) * rate) r := by
    simpa only [id, mul_one] using ((hasDerivAt_id r).const_mul rate).exp
  have hraw := ((hreal.ofReal_comp).mul_const (fourierL1 g ω)).const_mul ((𝓕⁻ ψ : Schwartz) ω)
  have hvalue : heightScalarFrequencyIntegrand (schwartzLinear 0 ψ) g r ω =
      (𝓕⁻ ψ : Schwartz) ω * (((Real.exp (rate * r) * rate : ℝ) : ℂ) * fourierL1 g ω) := by
    simp only [heightScalarFrequencyIntegrand, fourierInv_schwartzLinear, hfreq r hr.le,
      Complex.ofReal_mul, rate, Complex.ofReal_neg]
    ring
  rw [hvalue]
  apply hraw.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hr] with x hx
  simp only [heightScalarFrequencyIntegrand, hfreq x hx.le]

theorem hasDerivAt_heightScalarKernel (ψ : Schwartz) (g : L1) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun x => heightScalarKernel ψ x g) (heightScalarKernel (schwartzLinear 0 ψ) r g) r := by
  let M := r + 1
  let θ := schwartzLinear 0 ψ
  have hset : Set.Ioo 0 M ∈ 𝓝 r := Ioo_mem_nhds hr (lt_add_one _)
  have hbound : Integrable (fun ω : ℝ =>
      Real.exp ((1 / 4 : ℝ) * M) * ‖g‖ * ‖(𝓕⁻ θ : Schwartz) ω‖) volume :=
    ((𝓕⁻ θ : Schwartz).integrable (μ := volume)).norm.const_mul _
  have hlocal (ω x : ℝ) (hx : x ∈ Set.Ioo 0 M) :
      ‖heightScalarFrequencyIntegrand θ g x ω‖ ≤
        Real.exp ((1 / 4 : ℝ) * M) * ‖g‖ * ‖(𝓕⁻ θ : Schwartz) ω‖ := by
    apply norm_heightScalarFrequencyIntegrand_le θ g x ω _ le_rfl
    rw [Real.coe_toNNReal _ hx.1.le]
    exact hx.2.le
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := heightScalarFrequencyIntegrand ψ g) (F' := heightScalarFrequencyIntegrand θ g) hset
    (Eventually.of_forall fun x => (integrable_heightScalarFrequencyIntegrand ψ g x).aestronglyMeasurable)
    (integrable_heightScalarFrequencyIntegrand ψ g r)
    (integrable_heightScalarFrequencyIntegrand θ g r).aestronglyMeasurable
    (Eventually.of_forall hlocal) hbound
    (Eventually.of_forall fun ω x hx => hasDerivAt_heightScalarFrequencyIntegrand ψ g x ω hx.1)).2

theorem heightScalarKernel_sub (ψ : Schwartz) (g : L1) (R : ℝ≥0) :
    heightScalarKernel ψ (R : ℝ) g - schwartzTestL1 ψ g =
      ∫ r : ℝ in 0..(R : ℝ), heightScalarKernel (schwartzLinear 0 ψ) r g := by
  have hargs : Continuous (fun r : ℝ => (r, g)) := continuous_id'.prodMk continuous_const
  have hcont (θ : Schwartz) : Continuous (fun r : ℝ => heightScalarKernel θ r g) := by
    simpa only [Function.comp_def] using (continuous_heightScalarKernel θ).comp hargs
  rw [← heightScalarKernel_zero ψ g]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun r : ℝ => heightScalarKernel ψ r g)
    (f' := fun r : ℝ => heightScalarKernel (schwartzLinear 0 ψ) r g)
    (show (0 : ℝ) ≤ (R : ℝ) from R.property)
    (hcont ψ).continuousOn (fun r hr => hasDerivAt_heightScalarKernel ψ g r hr.1)
    ((hcont (schwartzLinear 0 ψ)).intervalIntegrable 0 (R : ℝ))).symm

theorem heightScalarKernel_lag_sub (ψ : Schwartz) (g : L1) (s t : ℝ) (hst : s ≤ t) :
    heightScalarKernel ψ (t - s) g - schwartzTestL1 ψ g =
      ∫ r : ℝ in s..t, heightScalarKernel (schwartzLinear 0 ψ) (r - s) g := by
  rw [intervalIntegral.integral_comp_sub_right (fun r : ℝ => heightScalarKernel (schwartzLinear 0 ψ) r g),
    sub_self]
  simpa only [Real.coe_toNNReal _ (sub_nonneg.mpr hst)] using
    heightScalarKernel_sub ψ g (t - s).toNNReal

end KS
