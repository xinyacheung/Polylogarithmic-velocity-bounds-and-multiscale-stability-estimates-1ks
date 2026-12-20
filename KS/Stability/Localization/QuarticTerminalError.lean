import KS.Stability.Localization.QuarticApproxMass

open MeasureTheory Set Filter
open scoped FourierTransform Topology

namespace KS.Stability

/-- A kernel with mass one and a controlled absolute tail can be
used at the terminal end of the actual cut-off equation. The
short terminal age is removed after applying this estimate. -/
theorem localQuartic_zero_kernel_approx_error :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ d > 0, ∃ C : ℝ, 0 ≤ C ∧
      ∀ ε ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Ioc (0 : ℝ) 1,
      ∀ (f : ℝ → ℂ) (q : ℂ) (A η : ℝ), 0 ≤ A → 0 ≤ η →
        AEStronglyMeasurable f volume →
        (∀ᵐ y ∂volume, ‖f y‖ ≤ A) → ‖q‖ ≤ A →
        (∀ᵐ y ∂volume, |y| < d → ‖f y-q‖ ≤ η) →
        let K := 𝓕⁻ (localQuarticMultiplier 0 ε τ)
        ‖(∫ y,K y*f y)-q‖ ≤ B*η+2*A*C*τ^(1/4 : ℝ) := by
  obtain ⟨B,hB,H⟩ := localQuartic_kernel_integrable 0
  refine ⟨B,hB,?_⟩
  intro d hd
  obtain ⟨C,hC,HT⟩ := localQuartic_zero_kernel_tail_mass d hd
  refine ⟨C,hC,?_⟩
  intro ε hε τ hτ f q A η hA hη hMf hF hq hNear
  dsimp only
  let K := 𝓕⁻ (localQuarticMultiplier 0 ε τ)
  let S := {y : ℝ | d ≤ |y|}
  have hS : MeasurableSet S := (isClosed_le continuous_const continuous_abs).measurableSet
  obtain ⟨hK,hKI⟩ := H ε hε τ hτ
  have hKI₀ : (∫ y,‖K y‖) ≤ B := by simpa using hKI
  have hM : (∫ y,K y) = 1 := localQuartic_kernel_zero_mass ε hε τ hτ
  have hfI : Integrable (fun y => K y*f y) := by
    refine (hK.norm.mul_const A).mono' (hK.aestronglyMeasurable.mul hMf) ?_
    exact hF.mono fun y hy => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  have he : (∫ y,K y*f y)-q = ∫ y,K y*(f y-q) := by
    simp_rw [mul_sub]
    rw [integral_sub hfI (hK.mul_const q),integral_mul_const,hM,one_mul]
  have hN : Integrable (fun y => K y*(f y-q)) := by
    have hh := hfI.sub (hK.mul_const q)
    change Integrable (fun y => K y*f y-K y*q) at hh
    simpa only [mul_sub] using hh
  have hDom : Integrable (fun y => η*‖K y‖+2*A*(S.indicator (fun x => ‖K x‖)) y) :=
    (hK.norm.const_mul η).add ((hK.norm.indicator hS).const_mul (2*A))
  have hPoint : ∀ᵐ y ∂volume,
      ‖K y*(f y-q)‖ ≤ η*‖K y‖+2*A*(S.indicator (fun x => ‖K x‖)) y := by
    filter_upwards [hF,hNear] with y hy hn
    rw [norm_mul]
    by_cases hz : y ∈ S
    · rw [indicator_of_mem hz]
      have h := (norm_sub_le (f y) q).trans (add_le_add hy hq)
      nlinarith only [mul_le_mul_of_nonneg_left h (norm_nonneg (K y)),mul_nonneg hη (norm_nonneg (K y))]
    · rw [indicator_of_notMem hz,mul_zero,add_zero]
      have hn' := hn (lt_of_not_ge hz)
      simpa only [mul_comm η] using mul_le_mul_of_nonneg_left hn' (norm_nonneg (K y))
  rw [he]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae hN.norm hDom hPoint).trans ?_)
  rw [integral_add (hK.norm.const_mul η) ((hK.norm.indicator hS).const_mul _),
    integral_const_mul,integral_const_mul,integral_indicator hS]
  have hT := HT ε hε τ hτ
  calc
    _ ≤ η*B+2*A*(C*τ^(1/4 : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left hKI₀ hη) (mul_le_mul_of_nonneg_left hT (by positivity))
    _ = _ := by ring


end KS.Stability
