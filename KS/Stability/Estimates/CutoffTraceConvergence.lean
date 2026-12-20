import KS.Stability.Estimates.GapWeakMaterial
import KS.Stability.PhysicalSpace.LinearizedHeightCutoffFamily
import KS.Stability.PhysicalSpace.LinearizedHeightRegularizedL2
import KS.Stability.PhysicalSpace.HeightWeightAllLineBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter MeasureTheory
open scoped Topology NNReal

namespace KS.Stability

/-- Take the cutoff limit on an integrable endpoint energy density. -/
theorem cutoff_trace_convergence_on_window (χ : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
    (hg : Integrable g volume) (hm : ∀ n, Measurable (χ n))
    (hcap : ∀ n x, |χ n x| ≤ 1) (hone : ∀ x, ∀ᶠ n in atTop, χ n x = 1) :
    Tendsto (fun n => ∫ x, χ n x ^ 2 * g x) atTop (𝓝 (∫ x, g x)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖g x‖)
  · intro n
    exact ((hm n).pow_const 2).aestronglyMeasurable.mul hg.aestronglyMeasurable
  · exact hg.norm
  · intro n
    apply Eventually.of_forall
    intro x
    rw [norm_mul, norm_pow]
    have hχ : ‖χ n x‖ ≤ 1 := hcap n x
    simpa using mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hχ 2) (norm_nonneg (g x))
  · apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [hone x] with n hn
    simp [hn]


theorem physical_cutoff_trace_bound (g : ℝ → ℝ) (hg : Integrable g volume) :
    Tendsto (fun n : ℕ => ∫ x, physicalLinearizedHeightCutoff ((n : ℝ) + 1) x ^ 2 * g x)
      atTop (𝓝 (∫ x, g x)) := by
  apply cutoff_trace_convergence_on_window _ g hg
  · intro n
    exact (physicalLinearizedHeightCutoff_smooth _).continuous.measurable
  · intro n x
    have h := physicalLinearizedHeightCutoff_geometry (R := (n : ℝ) + 1) (by positivity) x
    simpa only [abs_of_nonneg h.1] using h.2.1
  · intro x
    obtain ⟨N, hN⟩ := exists_nat_gt |x|
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hx : |x| < (n : ℝ) + 1 := by linarith
    have h := physicalLinearizedHeightCutoff_geometry (R := (n : ℝ) + 1) (by positivity) x
    simpa using h.2.2.1 hx 0


/-- Use precisely the expanding spatial interval of the energy rectangle. -/
theorem physical_rectangle_trace (g : ℝ → ℝ) (hg : Integrable g volume) :
    Tendsto (fun n : ℕ => let R := (n : ℝ) + 1
      ∫ x in -(3*R)..3*R, physicalLinearizedHeightCutoff R x ^ 2 * g x)
      atTop (𝓝 (∫ x, g x)) := by
  apply (physical_cutoff_trace_bound g hg).congr'
  apply Eventually.of_forall
  intro n
  let R := (n : ℝ) + 1
  have hR : 0 < R := by dsimp [R]; positivity
  symm
  change (∫ x in -(3*R)..3*R, physicalLinearizedHeightCutoff R x ^ 2 * g x) =
    ∫ x, physicalLinearizedHeightCutoff R x ^ 2 * g x
  rw [intervalIntegral.integral_of_le (show -(3*R) ≤ 3*R by linarith)]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hout : 2*R < |x| := by
    by_contra! h
    exact hx ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩
  have hz : physicalLinearizedHeightCutoff R x = 0 := by
    simpa using (physicalLinearizedHeightCutoff_geometry hR x).2.2.2 hout 0
  simp [hz]


theorem weighted_trace_integrable_on_window (b V : ℝ → ℝ) (B : ℝ)
    (hb : Measurable b) (hB : ∀ x, -b x ≤ B)
    (hV : Integrable (fun x => V x ^ 2) volume) :
    Integrable (fun x => (Real.exp (-b x) * V x)^2/2) volume := by
  have hm : Measurable (fun x => Real.exp (-b x)^2) :=
    (Real.continuous_exp.measurable.comp hb.neg).pow_const 2
  have h := hV.bdd_mul hm.aestronglyMeasurable (c := Real.exp B ^ 2)
    (Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (Real.exp_nonneg _) (Real.exp_le_exp.mpr (hB x)) 2))
  simpa only [mul_pow] using h.div_const 2


/-- The two endpoint energies appear under one spatial integral in the rectangle identity. -/
theorem rectangle_energy_difference (ba bc Va Vc : ℝ → ℝ) (B : ℝ)
    (hma : Measurable ba) (hmc : Measurable bc)
    (ha : ∀ x, -ba x ≤ B) (hc : ∀ x, -bc x ≤ B)
    (hVa : Integrable (fun x => Va x ^ 2) volume)
    (hVc : Integrable (fun x => Vc x ^ 2) volume) :
    Tendsto (fun n : ℕ => let R := (n : ℝ) + 1
      ∫ x in -(3*R)..3*R,
        (Real.exp (-bc x) * (physicalLinearizedHeightCutoff R x * Vc x))^2/2 -
        (Real.exp (-ba x) * (physicalLinearizedHeightCutoff R x * Va x))^2/2)
      atTop (𝓝 (∫ x, (Real.exp (-bc x) * Vc x)^2/2 - (Real.exp (-ba x) * Va x)^2/2)) := by
  have hi := (weighted_trace_integrable_on_window bc Vc B hmc hc hVc).sub
    (weighted_trace_integrable_on_window ba Va B hma ha hVa)
  convert physical_rectangle_trace _ hi using 1
  funext n
  dsimp only
  apply intervalIntegral.integral_congr
  intro x _
  simp only [Pi.sub_apply]
  ring


theorem actual_rectangle_energy_traces
    (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀)
    (s T : ℝ≥0) (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) (ρ : Schwartz)
    (hcρ : HasCompactSupport (ρ : ℝ → ℂ)) (hρ : ∀ x, (ρ x).im = 0)
    (u v : TimeInterval T) (hu : 0 < (s : ℝ) + (u : ℝ)) (huv : (u : ℝ) ≤ v)
    {h θ : ℝ} (hh : 0 < h) :
    let b := physicalKSHeightWeight φ₀ hφ h θ
    let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P (centeredLinearizedHeightKernel ρ)
    let a := (s : ℝ) + (u : ℝ)
    let c := (s : ℝ) + (v : ℝ)
    Tendsto (fun n : ℕ => let R := (n : ℝ) + 1
      ∫ x in -(3*R)..3*R,
        (Real.exp (-b c x) * (physicalLinearizedHeightCutoff R x * V c x))^2/2 -
        (Real.exp (-b a x) * (physicalLinearizedHeightCutoff R x * V a x))^2/2)
      atTop (𝓝 (∫ x, (Real.exp (-b c x) * V c x)^2/2 - (Real.exp (-b a x) * V a x)^2/2)) := by
  dsimp only
  have hac' := add_le_add (le_refl (s : ℝ)) huv
  obtain ⟨B, _, hB⟩ := physicalKSHeightWeight_all_line_bounds φ₀ hφ (θ := θ) hh hu hac'
  obtain ⟨_, hb₁, _⟩ := physicalKSHeightWeight_first_weak_derivative φ₀ hφ (θ := θ) hh hu
  obtain ⟨_, hb₂, _⟩ := physicalKSHeightWeight_first_weak_derivative φ₀ hφ (θ := θ) hh (hu.trans_le hac')
  obtain ⟨_, _, hV⟩ := hP.regularized_jet_sq_integral φ₀ hφ s T P₀ P ρ hcρ hρ 0
  apply rectangle_energy_difference _ _ _ _ B hb₁.continuous.measurable hb₂.continuous.measurable
  · intro x
    exact (neg_le_abs _).trans (hB _ ⟨le_rfl, hac'⟩ x).1
  · intro x
    exact (neg_le_abs _).trans (hB _ ⟨hac', le_rfl⟩ x).1
  · simpa only [iteratedDeriv_zero] using (hV u).1
  · simpa only [iteratedDeriv_zero] using (hV v).1


end KS.Stability
