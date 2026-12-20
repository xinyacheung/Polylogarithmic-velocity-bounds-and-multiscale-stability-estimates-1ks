import KS.Stability.PhysicalSpace.SlopeUniformKernel

open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- Uniform in trajectory time and receiver weight. The one-sided bound
is enough in the energy production integral when the mollifier shrinks. -/
theorem slope_uniform_mass_upper {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
    (F : C(ι,L2)) (η : ℝ) (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∃ δ > 0, ∀ (ρ : Schwartz) (ε : ℝ), ε < δ →
      (∀ r, 0 ≤ (ρ r).re) → (∀ r, (ρ r).im = 0) → (∫ r, (ρ r).re) = 1 →
      (∀ r, ε < |r| → (ρ r).re = 0) → ∀ t (w : ℝ → ℝ), Measurable w →
      (∀ x, 0 ≤ w x ∧ w x ≤ 1) →
      let V := conservative_convolution (F t) ρ
      (∫ x, w x*(V x)^2) ≤ (∫ x,w x*((F t x).re)^2)+η*(2+‖F‖^2) := by
  obtain ⟨δ,hδ,H⟩ := compact_centered_tests F hη
  refine ⟨δ,hδ,?_⟩
  intro ρ ε he hp hr hm hs t w hw hb V
  let g := fun x => (F t x).re
  let D := fun x => V x-g x
  have heq (x : ℝ) := L2_conservative_test (F t) ρ x
  have HD := H ρ ε he hp hr hm hs t
  dsimp only at HD
  simp_rw [heq] at HD
  have hi : Integrable (fun x => (D x)^2) volume := HD.1
  have hD : (∫ x,(D x)^2) ≤ η^2 := HD.2
  have hg : Integrable (fun x => (g x)^2) volume := (Complex.reCLM.comp_memLp (F t)).integrable_sq
  have hnorm : (∫ x,(g x)^2) ≤ ‖F‖^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) (ContinuousMap.norm_coe_le_norm F t) 2)
    rw [l2_norm_sq_eq_integral]
    apply integral_mono hg (Lp.memLp (F t)).norm.integrable_sq
    intro x
    change (g x)^2 ≤ ‖F t x‖^2
    rw [← sq_abs (g x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  have hwg : Integrable (fun x => w x*(g x)^2) volume := by
    apply hg.mono' (hw.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    filter_upwards with x
    change ‖w x*(g x)^2‖ ≤ (g x)^2
    rw [Real.norm_of_nonneg (mul_nonneg (hb x).1 (sq_nonneg _))]
    simpa using mul_le_mul_of_nonneg_right (hb x).2 (sq_nonneg (g x))
  have hpt (x : ℝ) : w x*(V x)^2 ≤ w x*(g x)^2 + (1+η⁻¹)*(D x)^2+η*(g x)^2 := by
    have H₀ : (V x)^2 ≤ (g x)^2 + (1+η⁻¹)*(D x)^2+η*(g x)^2 := by
      apply (mul_le_mul_iff_of_pos_right hη).mp
      have hh := sq_nonneg (D x-η*g x)
      have he : η⁻¹*η=1 := inv_mul_cancel₀ hη.ne'
      dsimp only [D] at hh ⊢
      linear_combination hh - (V x-g x)^2*he
    have h₁ := mul_le_mul_of_nonneg_left H₀ (hb x).1
    have h₂ := mul_le_mul_of_nonneg_right (hb x).2 (show 0 ≤ (1+η⁻¹)*(D x)^2+η*(g x)^2 by positivity)
    linarith only [h₁,h₂]
  have HI := integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (hb x).1 (sq_nonneg (V x)))
    ((hwg.add (hi.const_mul (1+η⁻¹))).add (hg.const_mul η)) (.of_forall hpt)
  change (∫ x,w x*(V x)^2) ≤ ∫ x, w x*(g x)^2+(1+η⁻¹)*(D x)^2+η*(g x)^2 at HI
  rw [integral_add (f := fun x => w x*(g x)^2+(1+η⁻¹)*(D x)^2)
    (hwg.add (hi.const_mul (1+η⁻¹))) (hg.const_mul η),
    integral_add hwg (hi.const_mul (1+η⁻¹)),integral_const_mul,integral_const_mul] at HI
  have h₁ := mul_le_mul_of_nonneg_left hD (show 0 ≤ 1+η⁻¹ by positivity)
  have he : (1+η⁻¹)*η^2 = η^2+η := by field_simp
  rw [he] at h₁
  change _ ≤ (∫ x,w x*(g x)^2)+η*(2+‖F‖^2)
  nlinarith only [HI,h₁,mul_le_mul_of_nonneg_left hnorm hη.le,mul_le_mul_of_nonneg_left hη₁ hη.le]

end KS.Stability
