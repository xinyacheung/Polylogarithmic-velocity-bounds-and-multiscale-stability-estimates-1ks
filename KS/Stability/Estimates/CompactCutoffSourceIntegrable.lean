import KS.Stability.Estimates.CompactCutoffJointFourier

open MeasureTheory Set Filter
open scoped FourierTransform

namespace KS.Stability

/-- The actual finite-cutoff Fourier source is integrable jointly at
every positive lag cutoff, so its time integral and inverse Fourier
transform may be interchanged. -/
theorem localQuartic_compact_source_positive_age_integrable
    {f : ℝ → ℝ → ℂ} {a b d l r ε : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) 1) (hd : 0 < d) (hb : b-a ≤ 1) (j : ℕ)
    (hF : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ (univ : Set ℝ)))
    (hZero : ∀ t ∈ Icc a b, ∀ x ∉ Icc l r, f t x = 0) :
    Integrable (fun p : ℝ × ℝ => localQuarticMultiplier j ε (b-p.1) p.2*𝓕 (f p.1) p.2)
      ((volume.restrict (Ioc a (b-d))).prod volume) := by
  obtain ⟨hc,B,hB,hbf⟩ := fourier_joint_of_fixed_compact_cutoff hF hZero
  obtain ⟨K,hKi,hK⟩ := localQuartic_positive_age_frequency_majorant j hd
  let I := Ioc a (b-d)
  let S := I ×ˢ (univ : Set ℝ)
  let m := fun p : ℝ × ℝ => localQuarticMultiplier j ε (b-p.1) p.2
  have hm : Continuous m := by
    have hc₁ : Continuous (fun p : ℝ × ℝ => ((((2*Real.pi*p.2 : ℝ) : ℂ)*Complex.I)^j)) := by fun_prop
    have hc₂ : Continuous (fun p : ℝ × ℝ =>
      Real.exp (-(b-p.1)*((2*Real.pi*p.2)^4-ε*(2*Real.pi*p.2)^2))) := by fun_prop
    exact hc₁.mul (Complex.continuous_ofReal.comp hc₂)
  have he (p : ℝ × ℝ) (hp : p ∈ S) : p.1 ∈ Icc a b :=
    ⟨hp.1.1.le,hp.1.2.trans (sub_le_self _ hd.le)⟩
  have hC : ContinuousOn (fun p : ℝ × ℝ => m p*𝓕 (f p.1) p.2) S :=
    hm.continuousOn.mul (hc.mono fun p hp => ⟨he p hp,hp.2⟩)
  let μ : Measure ℝ := volume.restrict I
  have : IsFiniteMeasure μ := ⟨by
    simp only [μ,Measure.restrict_apply_univ,I,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have hM : Integrable (fun p : ℝ × ℝ => K p.2*B) (μ.prod volume) :=
    (hKi.mul_const B).comp_snd μ
  have hEq : μ.prod volume = (volume.prod volume).restrict S := by
    rw [show μ = volume.restrict I from rfl, Measure.restrict_prod_eq_prod_univ]
  apply hM.mono'
  · rw [hEq]
    exact (hC.aemeasurable (measurableSet_Ioc.prod MeasurableSet.univ)).aestronglyMeasurable
  · rw [hEq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ : MeasurableSet S)] with p hp
    change ‖m p*𝓕 (f p.1) p.2‖ ≤ K p.2*B
    rw [norm_mul]
    exact mul_le_mul ((hK p.2).2 ε hε (b-p.1)
      ⟨by have hh := hp.1.2; linarith,
       (sub_le_sub_left (he p hp).1 _).trans hb⟩) (hbf p.1 (he p hp) p.2)
      (norm_nonneg _) (hK p.2).1


end KS.Stability
