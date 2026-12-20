import KS.Stability.PhysicalSpace.LinearizedHeightStep
import KS.MildSolutions.HeightWeakTime
import KS.Stability.PhysicalSpace.ConjugationForm

open MeasureTheory SchwartzMap Filter
open scoped NNReal Topology

namespace KS.Stability

/-- Scalar time derivative for the actual weak primitive. This applies in
particular when the fixed Schwartz function is a spatial smoothing kernel
centered at any prescribed point. -/
theorem IsPhysicalLinearizedHeight.hasDerivAt_test (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) (ψ : Schwartz)
    (r : ℝ) (hr : r ∈ Set.Ioo 0 (T : ℝ)) :
    HasDerivAt
      (fun r => schwartzTestL2 ψ (h1ToL2 (P (Set.projIcc 0 (T : ℝ) T.property r))))
      (linearizedHeightWeakRHS φ₀ hφ s T P ψ r) r := by
  let F := linearizedHeightWeakRHS φ₀ hφ s T P ψ
  have hc : Continuous F := continuous_linearizedHeightWeakRHS φ₀ hφ s T P ψ
  have hFTC := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable (0 : ℝ) r) (hc.stronglyMeasurableAtFilter volume (𝓝 r)) hc.continuousAt
  apply (hFTC.const_add (schwartzTestL2 ψ (h1ToL2 P₀))).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
  let q : TimeInterval T := ⟨t, ht.1.le, ht.2.le⟩
  have hq : Set.projIcc 0 (T : ℝ) T.property t = q :=
    Set.projIcc_of_mem (a := (0 : ℝ)) (b := (T : ℝ)) T.property q.property
  have hl := (sub_eq_iff_eq_add.mp (hP.2.2 ψ q)).trans (add_comm _ _)
  exact (congrArg (fun w : TimeInterval T => schwartzTestL2 ψ (h1ToL2 (P w))) hq).trans hl

/-- A spatial Schwartz regularization of the true primitive on the observed
window. The time integral defines a differentiable extension and preserves
the actual values at both time endpoints. -/
noncomputable def linearizedHeightRegularizedValue (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T, H1)) (κ : ℝ → Schwartz) (t x : ℝ) : ℝ :=
  (schwartzTestL2 (κ x) (h1ToL2 P₀) +
    ∫ r : ℝ in 0..t - s, linearizedHeightWeakRHS φ₀ hφ s T P (κ x) r).re

theorem IsPhysicalLinearizedHeight.regularizedValue_at (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) (κ : ℝ → Schwartz)
    (t : TimeInterval T) (x : ℝ) :
    linearizedHeightRegularizedValue φ₀ hφ s T P₀ P κ ((s : ℝ) + t) x =
      (schwartzTestL2 (κ x) (h1ToL2 (P t))).re := by
  have ht := (sub_eq_iff_eq_add.mp (hP.2.2 (κ x) t)).trans (add_comm _ _)
  unfold linearizedHeightRegularizedValue
  rw [add_sub_cancel_left]
  exact congrArg Complex.re ht.symm

theorem hasDerivAt_linearizedHeightRegularizedValue (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T, H1)) (κ : ℝ → Schwartz) (t x : ℝ) :
    HasDerivAt (fun v => linearizedHeightRegularizedValue φ₀ hφ s T P₀ P κ v x)
      (linearizedHeightWeakRHS φ₀ hφ s T P (κ x) (t - s)).re t := by
  let F := linearizedHeightWeakRHS φ₀ hφ s T P (κ x)
  have hc : Continuous F := continuous_linearizedHeightWeakRHS φ₀ hφ s T P (κ x)
  have hf := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable (μ := volume) (0 : ℝ) (t - s))
    (hc.stronglyMeasurableAtFilter volume (𝓝 (t - s))) hc.continuousAt
  have hshift : HasDerivAt (fun v : ℝ => v - (s : ℝ)) 1 t :=
    (hasDerivAt_id t).sub_const (s : ℝ)
  have hh := (hf.const_add (schwartzTestL2 (κ x) (h1ToL2 P₀))).scomp t hshift
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (by simpa only [one_smul] using hh)

/-- The actual spatially tested primitive satisfies the same quadratic density
chain as in H1. The derivative here comes from the weak integral law and not
from pointwise temporal differentiability of the unregularized solution. -/
theorem physicalKSHeightWeight_ae_regularized_density_time (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T, H1)) (κ : ℝ → Schwartz)
    {h θ a c : ℝ} (hh : 0 < h) (ha : 0 < a) (hac : a ≤ c) :
    let b := physicalKSHeightWeight φ₀ hφ h θ
    let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P κ
    ∀ᵐ z ∂(volume.prod volume : Measure (ℝ × ℝ)), z.1 ∈ Set.Ioo a c →
      let Y := fun t => Real.exp (-b t z.2) * V t z.2
      let Q := Real.exp (-b z.1 z.2) * Y z.1
      HasDerivAt (fun t => (Y t)^2 / 2)
        (Q * (linearizedHeightWeakRHS φ₀ hφ s T P (κ z.2) (z.1 - s)).re -
          deriv (fun t => b t z.2) z.1 * (Y z.1)^2) z.1 := by
  dsimp only
  let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P κ
  have hd (t x : ℝ) := hasDerivAt_linearizedHeightRegularizedValue φ₀ hφ s T P₀ P κ t x
  filter_upwards [physicalKSHeightWeight_ae_energy_density_time φ₀ hφ
    (θ := θ) hh ha hac V (fun t x => (hd t x).differentiableAt)] with z hz
  intro ht
  have hz' := hz ht
  dsimp only at hz'
  rw [(hd z.1 z.2).deriv] at hz'
  exact hz'


end KS.Stability
