import KS.Stability.PhysicalSpace.FlankSamplingTime

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology

namespace KS.Stability

/-- A fixed true flank sample of the physical KS velocity. -/
noncomputable def physicalKSFlankSample (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (ψ : Schwartz) (t : ℝ) : ℝ :=
  ∫ x, (ψ x).re*physicalKSHeightSlope φ hφ t x

/-- Its exact time derivative with all derivatives on the flank kernel. -/
noncomputable def physicalKSFlankTimeRate (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (ψ : Schwartz) (t : ℝ) : ℝ :=
  (∫ x, ((schwartzLinear 0 ψ) x).re*physicalKSHeightSlope φ hφ t x)+
  (∫ x, ((SchwartzMap.derivCLM ℂ ℂ ψ) x).re*(physicalKSHeightSlope φ hφ t x)^2)/2

/-- The temporal cost of a physical flank only requires the actual
velocity amplitude on the supports of the two test coefficients. -/
theorem physicalKSFlankTimeRate_le (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (ψ : Schwartz) {t M : ℝ}
    (hU : ∀ x, (((schwartzLinear 0 ψ) x).re ≠ 0 ∨
      ((SchwartzMap.derivCLM ℂ ℂ ψ) x).re ≠ 0) →
      |physicalKSHeightSlope φ hφ t x| ≤ M) :
    |physicalKSFlankTimeRate φ hφ ψ t| ≤ M*(∫ x, |((schwartzLinear 0 ψ) x).re|)+
      (M^2/2)*(∫ x, |((SchwartzMap.derivCLM ℂ ℂ ψ) x).re|) := by
  let U := physicalKSHeightSlope φ hφ t
  let l := schwartzLinear 0 ψ
  let r := SchwartzMap.derivCLM ℂ ℂ ψ
  have hℓ : |∫ x, (l x).re*U x| ≤ M*(∫ x, |(l x).re|) := by
    rw [← Real.norm_eq_abs,← integral_const_mul]
    apply norm_integral_le_of_norm_le (((l.integrable (μ := volume)).re.abs).const_mul M)
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_mul,mul_comm M]
    by_cases h : (l x).re = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_left (hU x (Or.inl h)) (abs_nonneg _)
  have hρ : |∫ x, (r x).re*(U x)^2| ≤ M^2*(∫ x, |(r x).re|) := by
    rw [← Real.norm_eq_abs,← integral_const_mul]
    apply norm_integral_le_of_norm_le (((r.integrable (μ := volume)).re.abs).const_mul (M^2))
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (U x)),mul_comm (M^2)]
    by_cases h : (r x).re = 0
    · simp [h]
    · rw [← sq_abs (U x)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (hU x (Or.inr h)) 2) (abs_nonneg _)
  unfold physicalKSFlankTimeRate
  apply (abs_add_le _ _).trans
  change |∫ x, (l x).re*U x| + |(∫ x, (r x).re*(U x)^2)/2| ≤ _
  rw [abs_div,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ M*(∫ x, |(l x).re|)+(M^2*(∫ x, |(r x).re|))/2 :=
      add_le_add hℓ (div_le_div_of_nonneg_right hρ (by norm_num))
    _ = _ := by dsimp [l,r]; ring

/-- The actual two flank tests determine the reference center and the
positive amplitude. No temporal derivative of the sampled square is used. -/
theorem physicalKSFlank_parameters_time_deriv (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (l r : Schwartz) (K : ℝ) (hK : 0 < K)
    (aFloor : ℝ → ℝ) (ha : Differentiable ℝ aFloor) (ha₀ : ∀ x, 1 ≤ aFloor x)
    {t : ℝ} (ht : 0 < t) :
    let L := physicalKSFlankSample φ hφ l
    let R := physicalKSFlankSample φ hφ r
    let m := fun t => (L t+R t)/2
    let b := fun t => (L t-R t)/(2*K)
    let a := fun t => K*aFloor (b t)
    let Lₜ := physicalKSFlankTimeRate φ hφ l t
    let Rₜ := physicalKSFlankTimeRate φ hφ r t
    HasDerivAt m ((Lₜ+Rₜ)/2) t ∧
      HasDerivAt a (K*(deriv aFloor (b t)*((Lₜ-Rₜ)/(2*K)))) t ∧
      ∀ τ, K ≤ a τ := by
  dsimp only
  have hl := hasDerivAt_physicalKSHeightSlope_test φ hφ l ht
  have hr := hasDerivAt_physicalKSHeightSlope_test φ hφ r ht
  let b := fun t => (physicalKSFlankSample φ hφ l t-physicalKSFlankSample φ hφ r t)/(2*K)
  have H := (hl.fun_sub hr).div_const (2*K)
  refine ⟨(hl.fun_add hr).div_const 2,?_ ,fun τ => ?_⟩
  · exact (((ha (b t)).hasDerivAt.comp t H).const_mul K)
  · exact (mul_le_mul_of_nonneg_left (ha₀ (b τ)) hK.le).trans_eq' (mul_one K)


end KS.Stability