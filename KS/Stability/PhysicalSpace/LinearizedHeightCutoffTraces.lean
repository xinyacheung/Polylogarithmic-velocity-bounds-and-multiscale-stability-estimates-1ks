import KS.Stability.PhysicalSpace.HeightWeightAllLineBounds
import KS.Stability.PhysicalSpace.LinearizedHeightRegularizedL2
import KS.Stability.PhysicalSpace.LinearizedHeightCutoffFamily
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter MeasureTheory
open scoped Topology NNReal

namespace KS.Stability

/-- Take the cutoff limit on an integrable endpoint energy density. -/
theorem cutoff_trace_convergence (χ : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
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


theorem physical_cutoff_trace (g : ℝ → ℝ) (hg : Integrable g volume) :
    Tendsto (fun n : ℕ => ∫ x, physicalLinearizedHeightCutoff ((n : ℝ) + 1) x ^ 2 * g x)
      atTop (𝓝 (∫ x, g x)) := by
  apply cutoff_trace_convergence _ g hg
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
theorem physical_cutoff_rectangle_trace (g : ℝ → ℝ) (hg : Integrable g volume) :
    Tendsto (fun n : ℕ => let R := (n : ℝ) + 1
      ∫ x in -(3*R)..3*R, physicalLinearizedHeightCutoff R x ^ 2 * g x)
      atTop (𝓝 (∫ x, g x)) := by
  apply (physical_cutoff_trace g hg).congr'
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


theorem weighted_trace_integrable (b V : ℝ → ℝ) (B : ℝ)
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


/-- Actual endpoint trace for the same regularized primitive in the
finite-rectangle identity. -/
theorem IsPhysicalLinearizedHeight.regularized_cutoff_trace_tendsto
    (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0) (hs : 0 < s)
    (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) (ρ : Schwartz)
    (hcρ : HasCompactSupport (ρ : ℝ → ℂ)) (hρ : ∀ x, (ρ x).im = 0)
    (t : TimeInterval T) {h θ : ℝ} (hh : 0 < h) :
    let τ := (s : ℝ)+(t : ℝ)
    let b := physicalKSHeightWeight φ₀ hφ h θ τ
    let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P
      (centeredLinearizedHeightKernel ρ) τ
    Tendsto (fun n : ℕ => let R := (n : ℝ)+1
      ∫ x in -(3*R)..3*R, (Real.exp (-b x) * (physicalLinearizedHeightCutoff R x * V x))^2/2)
      atTop (𝓝 (∫ x, (Real.exp (-b x) * V x)^2/2)) := by
  dsimp only
  let τ := (s : ℝ)+(t : ℝ)
  let b := physicalKSHeightWeight φ₀ hφ h θ τ
  let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P
    (centeredLinearizedHeightKernel ρ) τ
  have ht : 0 < τ := add_pos_of_pos_of_nonneg hs t.property.1
  obtain ⟨B,_,hB⟩ := physicalKSHeightWeight_all_line_bounds φ₀ hφ (θ := θ) hh ht (le_refl τ)
  obtain ⟨_,hb,_⟩ := physicalKSHeightWeight_first_weak_derivative φ₀ hφ (θ := θ) hh ht
  obtain ⟨_,_,hV⟩ := hP.regularized_jet_sq_integral φ₀ hφ s T P₀ P ρ hcρ hρ 0
  have hV₂ : Integrable (fun x => (V x)^2) volume := by
    simpa only [iteratedDeriv_zero] using (hV t).1
  let g := fun x => (Real.exp (-b x) * V x)^2/2
  have hg : Integrable g volume :=
    weighted_trace_integrable b V B hb.continuous.measurable
      (fun x => (neg_le_abs _).trans (hB τ ⟨le_rfl,le_rfl⟩ x).1) hV₂
  refine (physical_cutoff_rectangle_trace g hg).congr' (Eventually.of_forall fun n => ?_)
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only [g]
  ring

end KS.Stability

