import KS.Stability.Estimates.ShellComparisonCost

open Set Filter MeasureTheory
open scoped ENNReal

namespace KS.Stability

/-- Only the adjoint jet needs the exponential tail on the shell. The forward
jet keeps its unweighted energy. μ may be the restricted spacetime measure. -/
theorem shell_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F G : Fin 3 → Ω → ℂ) (b c v : Ω → ℝ) (T : Ω → ℂ) (X Y : Ω → ℝ)
    (L₁ L₂ Lᵥ δ : ℝ) (h₁ : 0 ≤ L₁) (h₂ : 0 ≤ L₂) (hᵥ : 0 ≤ Lᵥ)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hT : AEStronglyMeasurable T μ)
    (hF : ∀ᵐ p ∂μ, ∀ i, ‖F i p‖ ≤ X p)
    (hG : ∀ᵐ p ∂μ, ∀ i, ‖G i p‖ ≤ Real.exp (-δ)*Y p)
    (hcap : ∀ᵐ p ∂μ, |b p| ≤ L₁ ∧ |c p| ≤ L₂ ∧ |v p*b p| ≤ Lᵥ)
    (he : ∀ᵐ p ∂μ, T p =
      -F 2 p*star (2*(b p : ℂ)*G 1 p+(c p : ℂ)*G 0 p)+
      (2*(b p : ℂ)*F 1 p+(c p : ℂ)*F 0 p)*star (G 2 p)+
      (b p : ℂ)*F 1 p*star (G 0 p)-F 0 p*star ((b p : ℂ)*G 1 p)+
      ((v p*b p : ℝ) : ℂ)*F 0 p*star (G 0 p)) :
    Integrable T μ ∧ ‖∫ p, T p ∂μ‖ ≤
      ((6*L₁+2*L₂+Lᵥ)*Real.exp (-δ))*Real.sqrt (∫ p, (X p)^2 ∂μ)*Real.sqrt (∫ p, (Y p)^2 ∂μ) := by
  let K := (6*L₁+2*L₂+Lᵥ)*Real.exp (-δ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have H : ∀ᵐ p ∂μ, ‖T p‖ ≤ K*(X p*Y p) := by
    filter_upwards [hF,hG,hcap,he] with p hf hg hc h
    rw [h]
    exact (shell_pairing_cost _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc.1 hc.2.1 hc.2.2
      (hf 0) (hf 1) (hf 2) (hg 0) (hg 1) (hg 2)).trans_eq (by dsimp only [K]; ring)
  have hP := memLp_one_iff_integrable.mp (hX.fun_mul (r := 1) hY)
  have hB := hP.const_mul K
  have hI : Integrable T μ := hB.mono' hT H
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (hF.mono fun p hp => (norm_nonneg _).trans (hp 0))
    (hG.mono fun p hp => nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hp 0)) (Real.exp_pos _))
    (by simpa using hX) (by simpa using hY)
  have hXY : (∫ p, X p*Y p ∂μ) ≤ Real.sqrt (∫ p, (X p)^2 ∂μ)*Real.sqrt (∫ p, (Y p)^2 ∂μ) := by
    simpa [Real.sqrt_eq_rpow] using hcs
  refine ⟨hI,?_⟩
  have Hb := (norm_integral_le_integral_norm T).trans (integral_mono_ae hI.norm hB H)
  rw [integral_const_mul] at Hb
  exact Hb.trans ((mul_le_mul_of_nonneg_left hXY hK).trans_eq (by dsimp only [K]; ring))

end KS.Stability
