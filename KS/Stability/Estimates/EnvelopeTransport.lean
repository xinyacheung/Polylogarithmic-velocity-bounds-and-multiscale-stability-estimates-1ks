import KS.Stability.Estimates.GapWeakMaterial
import Mathlib.MeasureTheory.Integral.Prod

open Set Filter MeasureTheory
open scoped NNReal Topology

namespace KS.Stability

/-- Spatial slope of the actual two-foot envelope. -/
noncomputable def physicalKSEnvelopeSlope (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (h t x : ℝ) : ℝ :=
  deriv (twoFootEnvelope (physicalKSHeight φ₀ hφ t) h) x

theorem physicalKSHeightGap_slope_identities (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (x : ℝ) :
    let Δ := physicalKSHeightGap φ₀ hφ h t
    let p := physicalKSEnvelopeSlope φ₀ hφ h t
    HasDerivAt Δ (physicalKSHeightSlope φ₀ hφ t x - p x) x ∧
      deriv p x * Δ x = -(Δ x / h) := by
  dsimp only
  let H := physicalKSHeight φ₀ hφ t
  let U := physicalKSHeightSlope φ₀ hφ t
  let C := twoFootEnvelope H h
  let Δ := physicalKSHeightGap φ₀ hφ h t
  let p := physicalKSEnvelopeSlope φ₀ hφ h t
  obtain ⟨L, _, hL⟩ := physicalKSHeight_space_lipschitz_on φ₀ hφ ht (le_refl t)
  have hLip := hL t ⟨le_rfl, le_rfl⟩
  have hU (y : ℝ) := (physicalKSHeight_derivative_laws φ₀ hφ ht y).1
  have hC := twoFootEnvelope_differentiable hh hLip hU
  have hd : HasDerivAt Δ (U x - p x) x := (hU x).fun_sub (hC x).hasDerivAt
  refine ⟨hd, ?_⟩
  change deriv p x * Δ x = -(Δ x / h)
  rcases lt_or_eq_of_le (sub_nonneg.mp (twoFootEnvelope_gap_bound hh hLip x).1) with hgap | heq
  · obtain ⟨l, r, hl, hr, _, _, _, hatt⟩ := twoFootEnvelope_gap_component_feet hh hLip hU hgap
    have hc := (twoFootEnvelope_deriv_on_attained_chord hh hLip hU hl hr hatt).2.2
    let B := liftedChordSlope H h l r
    have hline : HasDerivAt (fun y : ℝ => B - y / h) (-(1 / h)) x := by
      simpa only [id_eq, one_div] using (((hasDerivAt_id x).div_const h).const_sub B)
    have hLoc : p =ᶠ[nhds x] (fun y => B - y / h) := by
      filter_upwards [Ioo_mem_nhds hl hr] with y hy using hc y ⟨hy.1.le, hy.2.le⟩
    rw [(hline.congr_of_eventuallyEq hLoc).deriv]
    ring
  · have hzero : Δ x = 0 := sub_eq_zero.mpr heq.symm
    rw [hzero]
    ring

/-- The actual material law transported with the envelope slope has the favorable sign. -/
theorem physicalKSHeightGap_envelope_material_ae_prod (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {h a b : ℝ}
    (hh : 0 < h) (ha : 0 < a) (hab : a ≤ b) :
    let Δ := physicalKSHeightGap φ₀ hφ h
    let p := physicalKSEnvelopeSlope φ₀ hφ h
    ∀ᵐ z ∂(volume.prod volume : Measure (ℝ × ℝ)), z.1 ∈ Ioo a b →
      deriv (fun s => Δ s z.2) z.1 + p z.1 z.2 * deriv (Δ z.1) z.2 =
        physicalKSHeightLinearTerm φ₀ hφ z.1 z.2 - physicalKSFootError φ₀ hφ h hab z +
          physicalKSFootGeometry φ₀ hφ h hab z - (deriv (Δ z.1) z.2) ^ 2 / 2 := by
  dsimp only
  filter_upwards [physicalKSHeightGap_material_ae_prod φ₀ hφ hh ha hab] with z hz
  intro ht
  have hd := (physicalKSHeightGap_slope_identities φ₀ hφ hh (ha.trans ht.1) z.2).1.deriv
  have hm := hz ht
  nlinarith only [hm, congrArg (fun v : ℝ =>
    v * deriv (physicalKSHeightGap φ₀ hφ h z.1) z.2) hd]
  
end KS.Stability
