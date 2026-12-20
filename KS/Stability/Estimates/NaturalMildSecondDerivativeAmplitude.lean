import KS.Stability.Estimates.NaturalStaggeredDuhamelAmplitude

open MeasureTheory Set SchwartzMap LineDeriv
open scoped NNReal

namespace KS.Stability

/-- Move a derivative to the source before applying the short Duhamel
kernel. This uses the weak derivatives carried by H² itself. -/
theorem natural_evolution_shift_D2_D3 (η : ℝ) (s : ℝ≥0) (hs : 0 < s) (G : H2) :
    evolutionD2 η s hs (h2ToL2 G) = evolutionD1 η s hs (h2D1 G) ∧
    evolutionD3 η s hs (h2ToL2 G) = evolutionD2 η s hs (h2D1 G) := by
  have h : evolutionD2 η s hs (h2ToL2 G) = evolutionD1 η s hs (h2D1 G) := by
    apply l2_toDistribution_injective
    change (evolutionD2 η s hs (h2ToL2 G) : 𝓢'(ℝ, ℂ)) =
      (evolutionD1 η s hs (h2D1 G) : 𝓢'(ℝ, ℂ))
    rw [← distribution_derivative_evolutionD1, evolutionD1_h2ToL2,
      distribution_derivative_evolution]
  refine ⟨h,?_⟩
  apply l2_toDistribution_injective
  change (evolutionD3 η s hs (h2ToL2 G) : 𝓢'(ℝ, ℂ)) =
    (evolutionD2 η s hs (h2D1 G) : 𝓢'(ℝ, ℂ))
  rw [← distribution_derivative_evolutionD2,h,distribution_derivative_evolutionD1]

/-- The actual second derivative of the positive-time W34 trajectory,
with the integrable second-derivative nonlinear kernel. -/
theorem unweighted_mild_second_derivative_amplitude :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a T : ℝ≥0) (ha : 0 < a) (_haT : a ≤ T)
      (f : L2) (u : Trajectory T) (_ : IsWeightedMildSolution 0 T f u)
      (t : Icc (a : ℝ) (T : ℝ)) (_ : (a : ℝ) < t) (_ : (t : ℝ)-(a : ℝ) ≤ 1)
      (A B : ℝ) (_ : 0 ≤ A) (_ : 0 ≤ B),
      let U := mildH2TrajectoryFrom 0 a T ha f u
      (∀ s : Icc (a : ℝ) (T : ℝ), (s : ℝ) < t →
        ∀ᵐ x ∂volume, ‖h2ToL2 (U s) x‖ ≤ A ∧ ‖h2D1 (U s) x‖ ≤ B) →
      ∀ᵐ x ∂volume, ‖h2D2 (U t) x‖ ≤
        C*B*((t : ℝ)-(a : ℝ))^(-(1/4) : ℝ)+4*C*A*B*((t : ℝ)-(a : ℝ))^(1/2 : ℝ) := by
  obtain ⟨C,hC,H⟩ := short_staggered_Duhamel_amplitude
  refine ⟨C,hC,?_⟩
  intro a T ha haT f u hu t hat ht₁ A B hA hB
  dsimp only
  intro hUB
  let U := mildH2TrajectoryFrom 0 a T ha f u
  let a₀ := h2TailStartTime haT
  let g := h2TailSquareData h2D1 U
  have hτ : 0 < h2TailElapsed t := sub_pos.mpr hat
  have hEq : h2D2 (U t) =
      evolutionD1 0 (h2TailElapsed t) hτ (h2D1 (U a₀)) -
        ∫ s in (a : ℝ)..(t : ℝ),
          tailDerivativeIntegrand 0 (fun r => evolutionD2 0 r.val r.property) haT g (t : ℝ) s := by
    have H := congrArg (fun V : C(Icc (a : ℝ) (T : ℝ), H2) => h2D2 (V t))
      (h2TailRestart_eq_mildH2TrajectoryFrom 0 a T ha haT f u hu)
    change h2D2 (h2TailRestart 0 haT U t) = h2D2 (U t) at H
    rw [h2TailRestart_apply,map_sub,h2D2_evolutionH2,h2D2_h2TailIntegral] at H
    have hLinear :
        evolution 0 (h2TailElapsed t) (h2D2 (U a₀)) =
          evolutionD1 0 (h2TailElapsed t) hτ (h2D1 (U a₀)) := by
      apply fourierL2.injective
      apply Lp.ext
      filter_upwards [coeFn_fourierL2_evolution 0 (h2TailElapsed t) (h2D2 (U a₀)),
        coeFn_fourierL2_evolutionD1 0 (h2TailElapsed t) hτ (h2D1 (U a₀)),
        coeFn_fourierL2_h2D2_from_D1 (U a₀)] with ω h₁ h₂ h₃
      simp only [h₁,h₂,h₃,derivativeFrequencyMultiplier,
        Complex.ofReal_mul,Complex.ofReal_ofNat]
      ring
    rw [hLinear] at H
    rw [← H]
    congr 1
    apply intervalIntegral.integral_congr_Ioo_of_le hat.le
    intro s hs
    have hsTail : s ∈ Icc (a : ℝ) (T : ℝ) := ⟨hs.1.le,hs.2.le.trans t.property.2⟩
    rw [tailDerivativeIntegrand_of_mem 0 _ haT _ _ s hsTail hs.2,
      tailDerivativeIntegrand_of_mem 0 _ haT _ _ s hsTail hs.2]
    congr 1
    exact (natural_evolution_shift_D2_D3 _ _ _ _).2
  have hg (s : Icc (a : ℝ) (T : ℝ)) (hs : (s : ℝ) < t) :
      ∀ᵐ x ∂volume, ‖g s x‖ ≤ 2*A*B := by
    have e : g s = h2Product1 (U s) (U s) := by
      rw [h2TailSquareData_apply,h2D1_h2Mul]
    rw [e]
    filter_upwards [hUB s hs,coeFn_h2Product1 (U s) (U s)] with x hx he
    rw [he]
    calc
      _ ≤ ‖h2D1 (U s) x * h2ToL2 (U s) x‖ + ‖h2ToL2 (U s) x * h2D1 (U s) x‖ := norm_add_le _ _
      _ ≤ B*A+A*B := by
        simp only [norm_mul]
        exact add_le_add (mul_le_mul hx.2 hx.1 (norm_nonneg _) hB)
          (mul_le_mul hx.1 hx.2 (norm_nonneg _) hA)
      _ = 2*A*B := by ring
  have hf := (hUB a₀ hat).mono fun _ hx => hx.2
  rw [hEq]
  filter_upwards [H a T haT t hat ht₁ (h2D1 (U a₀)) g B (2*A*B) hB (by positivity) hf hg]
    with x hx
  convert hx using 1; ring


end KS.Stability
