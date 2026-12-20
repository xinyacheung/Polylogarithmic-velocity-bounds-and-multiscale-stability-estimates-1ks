import KS.Stability.PhysicalSpace.SlopeFixedFlux
import KS.Regularity.DerivativeCompatibility

open Filter MeasureTheory SchwartzMap
open scoped NNReal
namespace KS.Stability

/-- Identify the actual L¹ mixed source with its L² realization on a
bounded physical background, with no derivative of the background. -/
theorem slope_physical_source_L2 (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) (t : TimeInterval T) (z : L2) (M : ℝ)
    (hcap : ∀ x, |physicalKSHeightSlope φ hφ ((s:ℝ)+t.val) x| ≤ M) :
    let u := shiftedKSHeightSlope φ hφ s T t
    let g := productL1 u z+productL1 z u
    ∃ G : L2, (g : ℝ → ℂ) =ᵐ[volume] G ∧ ‖G‖ ≤ M*‖z‖ := by
  intro u g
  let U := physicalKSHeightSlope φ hφ ((s:ℝ)+t.val)
  have hc : Continuous U := (physicalKSHeightSlope_lipschitz φ hφ (add_pos_of_pos_of_nonneg (show (0:ℝ)<s from hs) t.property.1)).choose_spec.continuous
  let F := fun x => (U x : ℂ)*z x
  have hm : AEStronglyMeasurable F volume :=
    (Complex.continuous_ofReal.comp hc).aestronglyMeasurable.mul (Lp.aestronglyMeasurable z)
  have hb (x : ℝ) : ‖F x‖ ≤ M*‖z x‖ := by
    change ‖(U x : ℂ)*z x‖ ≤ _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hcap x) (norm_nonneg _)
  have hF := (Lp.memLp z).of_le_mul hm (.of_forall hb)
  let G := hF.toLp F
  have he : (G : ℝ → ℂ) =ᵐ[volume] F := hF.coeFn_toLp
  have hp : 0 < s+timeNNReal t := lt_of_lt_of_le hs (le_add_of_nonneg_right zero_le)
  refine ⟨G,(linearizedHeight_physical_source_ae φ hφ s T t hp z).trans he.symm,?_⟩
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  exact he.mono fun x hx => hx ▸ hb x

/-- One spatial derivative and the terminal Bessel H² cost of the same
true flux at a positive physical lag. The t^(-3/4) kernel is integrable. -/
theorem slope_physical_source_kernels (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) (t : TimeInterval T) (z : L2) (M : ℝ)
    (hcap : ∀ x, |physicalKSHeightSlope φ hφ ((s:ℝ)+t.val) x| ≤ M)
    (v : ℝ≥0) (hv : 0 < v) :
    let u := shiftedKSHeightSlope φ hφ s T t
    let g := productL1 u z+productL1 z u
    ‖endpoint1 0 v hv g‖ ≤ (2*Real.exp ((1/2:ℝ)*v.val)*v.val^(-(1/4:ℝ)))*(M*‖z‖) ∧
    h2N2 (endpoint1H2 0 v hv g) ≤ Real.exp ((1/2:ℝ)*v.val)*
      (2*v.val^(-(1/4:ℝ))+8*v.val^(-(3/4:ℝ)))*(M*‖z‖) := by
  intro u g
  obtain ⟨G,he,hG⟩ := slope_physical_source_L2 φ hφ s T hs t z M hcap
  rw [endpoint1_eq_evolutionD1 0 v hv g G he,endpoint1H2_eq_evolutionD1ToH2 0 v hv g G he]
  have h₁ := norm_evolutionD1_apply_le 0 v hv G
  have h₂ := h2N2_evolutionD1ToH2_le 0 v hv G
  simp only [sub_zero] at h₁ h₂
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_left hG (by positivity)),h₂.trans (mul_le_mul_of_nonneg_left hG (by positivity))⟩

end KS.Stability
