import KS.Stability.PhysicalSpace.LinearizedHeightCutoffFamily
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Set Filter MeasureTheory
open scoped Topology

namespace KS.Stability

/-- Spatial cutoff applied to the three slots in the second-order weak
energy pairing. This uses the product rule before taking any limit. -/
noncomputable def linearizedHeightCutoffJet (R x : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![physicalLinearizedHeightCutoff R x * v 0,
    physicalLinearizedHeightCutoff R x * v 1 + deriv (physicalLinearizedHeightCutoff R) x * v 0,
    physicalLinearizedHeightCutoff R x * v 2 +
      2 * deriv (physicalLinearizedHeightCutoff R) x * v 1 +
      iteratedDeriv 2 (physicalLinearizedHeightCutoff R) x * v 0]

theorem linearizedHeightCutoffJet_eventually_eq (x : ℝ) (v : Fin 3 → ℝ) :
    ∀ᶠ n : ℕ in atTop, linearizedHeightCutoffJet (n+1 : ℝ) x v = v := by
  obtain ⟨N, hN⟩ := exists_nat_gt |x|
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hR : 0 < (n : ℝ)+1 := by positivity
  have h := (physicalLinearizedHeightCutoff_geometry hR x).2.2.1 (by linarith)
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [iteratedDeriv_zero, iteratedDeriv_one, Nat.one_ne_zero, ite_false,
    Nat.reduceEqDiff] at h0 h1 h2
  funext j
  fin_cases j <;> simp [linearizedHeightCutoffJet, h0, h1, h2]

theorem linearizedHeightCutoffJet_measurable {Ω : Type*} [MeasurableSpace Ω]
    (x : Ω → ℝ) (hx : Measurable x) (v : Ω → Fin 3 → ℝ)
    (hv : ∀ j, Measurable (fun ω => v ω j)) (R : ℝ) (i : Fin 3) :
    Measurable (fun ω => linearizedHeightCutoffJet R (x ω) (v ω) i) := by
  have hc := physicalLinearizedHeightCutoff_smooth R
  have h₀ := hc.continuous.measurable.comp hx
  have hc₁ : ContDiff ℝ 1 (physicalLinearizedHeightCutoff R) := hc.of_le (by decide)
  have h₁ : Measurable (fun ω => deriv (physicalLinearizedHeightCutoff R) (x ω)) :=
    hc₁.continuous_deriv_one.measurable.comp hx
  have h₂ := (ContDiff.continuous_iteratedDeriv 2 hc (by decide)).measurable.comp hx
  fin_cases i
  · exact h₀.mul (hv 0)
  · exact (h₀.mul (hv 1)).add (h₁.mul (hv 0))
  · exact ((h₀.mul (hv 2)).add ((measurable_const.mul h₁).mul (hv 1))).add (h₂.mul (hv 0))

/-- Uniform integrable domination for the weak-jet products; the constant
depends only on the fixed dimension three and the reference cutoff. -/
theorem linearizedHeightCutoffJet_sq_cap :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (R x : ℝ) (v : Fin 3 → ℝ) (i : Fin 3), 1 ≤ R →
      (linearizedHeightCutoffJet R x v i)^2 ≤ B * ((v 0)^2+(v 1)^2+(v 2)^2) := by
  obtain ⟨B,hB,hcap⟩ := physicalLinearizedHeightCutoff_derivative_cap
  refine ⟨3*(1+4*B^2), by positivity, fun R x v i hR => ?_⟩
  let c := physicalLinearizedHeightCutoff R x
  let a := deriv (physicalLinearizedHeightCutoff R) x
  let b := iteratedDeriv 2 (physicalLinearizedHeightCutoff R) x
  have hR₀ : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hdiv : B / R ≤ B := (div_le_iff₀ hR₀).mpr (by nlinarith only [mul_nonneg hB (sub_nonneg.mpr hR)])
  obtain ⟨hc₀,hc₁,_,_⟩ := physicalLinearizedHeightCutoff_geometry hR₀ x
  have hc : c^2 ≤ 1 := by
    simpa [c] using pow_le_pow_left₀ hc₀ hc₁ 2
  have ha₁ : |a| ≤ B := by simpa [a] using (hcap R x 1 hR le_rfl (by decide)).trans hdiv
  have hb₁ : |b| ≤ B := (hcap R x 2 hR (by decide) (by decide)).trans hdiv
  have ha : a^2 ≤ B^2 := by rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg _) ha₁ 2
  have hb : b^2 ≤ B^2 := by rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg _) hb₁ 2
  have hu (j : Fin 3) : (c*v j)^2 ≤ (v j)^2 := by
    rw [mul_pow]; simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (sq_nonneg (v j))
  have hav (j : Fin 3) : (a*v j)^2 ≤ B^2*(v j)^2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right ha (sq_nonneg (v j))
  have hbv (j : Fin 3) : (b*v j)^2 ≤ B^2*(v j)^2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right hb (sq_nonneg (v j))
  have hBv (j : Fin 3) : 0 ≤ B^2*(v j)^2 := by positivity
  fin_cases i
  · change (c*v 0)^2 ≤ _
    nlinarith only [hu 0, sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), hBv 0, hBv 1, hBv 2]
  · change (c*v 1+a*v 0)^2 ≤ _
    nlinarith only [hu 1, hav 0, sq_nonneg (c*v 1-a*v 0), sq_nonneg (v 0),
      sq_nonneg (v 1), sq_nonneg (v 2), hBv 0, hBv 1, hBv 2]
  · change (c*v 2+2*a*v 1+b*v 0)^2 ≤ _
    nlinarith only [hu 2, hav 1, hbv 0, sq_nonneg (c*v 2-2*a*v 1),
      sq_nonneg (c*v 2-b*v 0), sq_nonneg (2*a*v 1-b*v 0), sq_nonneg (v 0),
      sq_nonneg (v 1), sq_nonneg (v 2), hBv 0, hBv 1, hBv 2]

/-- Dominated convergence for each cutoff weak-energy pairing. The same
lemma works on a time slab times the line, and on an endpoint slice. -/
theorem linearizedHeightCutoffJet_pairing_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (x : Ω → ℝ) (hx : Measurable x) (v : Ω → Fin 3 → ℝ)
    (hv : ∀ j, Measurable (fun ω => v ω j))
    (hv₂ : ∀ j, Integrable (fun ω => (v ω j)^2) μ)
    (g : Ω → ℝ) (hg : Measurable g) {K : ℝ} (hK : 0 ≤ K)
    (hgK : ∀ᵐ ω ∂μ, |g ω| ≤ K) (i j : Fin 3) :
    Tendsto (fun n : ℕ => ∫ ω, g ω *
      linearizedHeightCutoffJet (n+1 : ℝ) (x ω) (v ω) i *
      linearizedHeightCutoffJet (n+1 : ℝ) (x ω) (v ω) j ∂μ) atTop
      (𝓝 (∫ ω, g ω * v ω i * v ω j ∂μ)) := by
  obtain ⟨B,hB,hcap⟩ := linearizedHeightCutoffJet_sq_cap
  let D := fun ω => (v ω 0)^2+(v ω 1)^2+(v ω 2)^2
  have hD : Integrable D μ := ((hv₂ 0).add (hv₂ 1)).add (hv₂ 2)
  apply tendsto_integral_of_dominated_convergence (fun ω => K*B*D ω)
  · intro n
    exact ((hg.mul (linearizedHeightCutoffJet_measurable x hx v hv _ i)).mul
      (linearizedHeightCutoffJet_measurable x hx v hv _ j)).aestronglyMeasurable
  · exact hD.const_mul (K*B)
  · intro n
    filter_upwards [hgK] with ω hω
    let a := linearizedHeightCutoffJet (n+1 : ℝ) (x ω) (v ω) i
    let b := linearizedHeightCutoffJet (n+1 : ℝ) (x ω) (v ω) j
    have hR : 1 ≤ (n : ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have ha : a^2 ≤ B*D ω := hcap _ _ _ _ hR
    have hb : b^2 ≤ B*D ω := hcap _ _ _ _ hR
    have hab : |a| * |b| ≤ B*D ω := by
      have hh := sq_nonneg (|a|-|b|)
      rw [sub_sq, sq_abs, sq_abs] at hh
      linarith
    change ‖g ω*a*b‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc, mul_assoc]
    exact mul_le_mul hω hab (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hK
  · filter_upwards with ω
    have hE := linearizedHeightCutoffJet_eventually_eq (x ω) (v ω)
    apply tendsto_const_nhds.congr'
    filter_upwards [hE] with n hn
    simp [hn]


end KS.Stability
