import KS.Stability.Estimates.HeightUniformDriftLipschitz
import KS.Stability.PhysicalSpace.LinearizedHeightSpatialSmoothing

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ENNReal

namespace KS.Stability

/-- The probability measure attached to the very same spatial test kernel. -/
noncomputable def centeredHeightKernelMeasure (ρ : Schwartz) : Measure ℝ :=
  volume.withDensity (fun r => ENNReal.ofReal (ρ r).re)

theorem centeredHeightKernelMeasure_probability (ρ : Schwartz)
    (hρ : ∀ r, 0 ≤ (ρ r).re) (hmass : (∫ r, (ρ r).re) = 1) :
    IsProbabilityMeasure (centeredHeightKernelMeasure ρ) := by
  constructor
  unfold centeredHeightKernelMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (show Integrable (fun y => (ρ y).re) volume from ρ.integrable.re) (Eventually.of_forall hρ),
    hmass, ENNReal.ofReal_one]

theorem centeredHeightKernelMeasure_ae_radius (ρ : Schwartz) {ε : ℝ}
    (hρ : ∀ r, ε < |r| → (ρ r).re = 0) :
    ∀ᵐ r ∂centeredHeightKernelMeasure ρ, |r| ≤ ε := by
  apply (ae_withDensity_iff ((Complex.continuous_re.comp ρ.continuous).measurable.ennreal_ofReal)).2
  filter_upwards with r hr
  by_contra! h
  exact hr (show ENNReal.ofReal (ρ r).re = 0 by rw [hρ r h, ENNReal.ofReal_zero])

/-- Change from the displacement variable to the input point without
changing the sign of the physical drift commutator. -/
theorem centeredHeightKernelMeasure_commutator (ρ : Schwartz)
    (hρ : ∀ r, 0 ≤ (ρ r).re) (U z : ℝ → ℝ) (x : ℝ) :
    (∫ r, (U x - U (x-r)) * z (x-r) ∂centeredHeightKernelMeasure ρ) =
      ∫ y, (ρ (x-y)).re * ((U x - U y) * z y) := by
  unfold centeredHeightKernelMeasure
  have hm₀ : Measurable (fun r => ENNReal.ofReal (ρ r).re) :=
    (Complex.continuous_re.comp ρ.continuous).measurable.ennreal_ofReal
  let g := fun r => (U x - U (x-r)) * z (x-r)
  have he₀ := integral_withDensity_eq_integral_toReal_smul (μ := (volume : Measure ℝ))
    hm₀ (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) g
  refine he₀.trans ?_
  dsimp only [g]
  simp only [ENNReal.toReal_ofReal (hρ _), smul_eq_mul]
  let F := fun y : ℝ => (ρ (x-y)).re * ((U x - U y) * z y)
  have he : MeasurableEmbedding (fun y : ℝ => x-y) :=
    (MeasurableEquiv.subLeft x).measurableEmbedding
  have hm := (Measure.measurePreserving_sub_left (volume : Measure ℝ) x).integral_comp he F
  refine (integral_congr_ae (Eventually.of_forall fun r => ?_)).trans hm
  dsimp only [F]
  rw [sub_sub_cancel]

/-- The previously proved radius gain now applies to the actual Schwartz
density, with the physical input-point sign, uniformly on the same tail. -/
theorem IsPhysicalLinearizedHeight.uniform_centered_kernel_commutator
    (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T δ : ℝ≥0)
    (hδ : 0 < δ) (hδT : δ ≤ T) (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) :
    ∃ (Z : C(Icc (δ : ℝ) (T : ℝ), H2)) (K : ℝ≥0),
      (∀ r, h2ToL2 (Z r) = h1D1 (P (includeTimeIntervalFrom δ T r))) ∧
      ∀ (r : Icc (δ : ℝ) (T : ℝ)) (ρ : Schwartz) (ε : ℝ),
        (∀ y, 0 ≤ (ρ y).re) → (∫ y, (ρ y).re) = 1 →
        (∀ y, ε < |y| → (ρ y).re = 0) →
        let U := physicalKSHeightSlope φ₀ hφ ((s : ℝ) + (r : ℝ))
        let z := fun x => (h2Representative0 (Z r) x).re
        let C := fun x => ∫ y, (ρ (x-y)).re * ((U x - U y) * z y)
        Integrable (fun x => (C x)^2) volume ∧
          (∫ x, (C x)^2) ≤ ((K : ℝ) * ε)^2 * ∫ x, (z x)^2 := by
  obtain ⟨Z, K, hZ, hK⟩ := hP.uniform_drift_commutator_on_tail φ₀ hφ s T δ hδ hδT P₀ P
  refine ⟨Z, K, hZ, ?_⟩
  intro r ρ ε hρ hm hr
  let ν := centeredHeightKernelMeasure ρ
  let hp : IsProbabilityMeasure ν := centeredHeightKernelMeasure_probability ρ hρ hm
  let U := physicalKSHeightSlope φ₀ hφ ((s : ℝ) + (r : ℝ))
  let z := fun x => (h2Representative0 (Z r) x).re
  have hC := @hK r ν hp ε (centeredHeightKernelMeasure_ae_radius ρ hr)
  have he : (fun x => ∫ y, (U x - U (x-y)) * z (x-y) ∂ν) =
      fun x => ∫ y, (ρ (x-y)).re * ((U x - U y) * z y) :=
    funext (centeredHeightKernelMeasure_commutator ρ hρ U z)
  let A := fun x => ∫ y, (U x - U (x-y)) * z (x-y) ∂ν
  let B := fun x => ∫ y, (ρ (x-y)).re * ((U x - U y) * z y)
  change Integrable (fun x => (A x)^2) volume ∧
    (∫ x, (A x)^2) ≤ ((K : ℝ) * ε)^2 * ∫ x, (z x)^2 at hC
  change Integrable (fun x => (B x)^2) volume ∧
    (∫ x, (B x)^2) ≤ ((K : ℝ) * ε)^2 * ∫ x, (z x)^2
  exact (show A = B from he) ▸ hC


end KS.Stability
