import KS.Stability.PhysicalSpace.LayerCutoffBulk
import KS.Stability.PhysicalSpace.LayerCutoffError
import KS.Stability.PhysicalSpace.LayerConsolidatedRectangle
import KS.Stability.PhysicalSpace.LayerCommutatorCutoff

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology

namespace KS.Stability

set_option maxHeartbeats 1500000 in
/-- Full-line energy of the actual regularized primitive, with both time
traces and the real bounded measurable material potential on the same
positive elapsed slab. The fixed-kernel commutator is still present. -/
theorem IsPhysicalLinearizedHeight.regularized_layer_full_line_energy {k : ℕ}
    (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0) (hs : 0 < s)
    (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) (ρ : Schwartz) (ε : ℝ)
    (hcρ : HasCompactSupport (ρ : ℝ → ℂ)) (hρ : ∀ x, (ρ x).im = 0)
    (hρ₀ : ∀ x, 0 ≤ (ρ x).re) (hm : (∫ x, (ρ x).re) = 1)
    (hε : ∀ x, ε < |x| → (ρ x).re = 0)
    (a₀ c₀ : TimeInterval T) (ha₀ : 0 < (a₀ : ℝ)) (hac₀ : (a₀ : ℝ) ≤ c₀)
    (h θ : Fin k → ℝ) (hh : ∀ j, 0 < h j) (hθ : ∀ j, 0 ≤ θ j) :
    let a := (s : ℝ)+(a₀ : ℝ)
    let c := (s : ℝ)+(c₀ : ℝ)
    let hac : a ≤ c := add_le_add (le_refl _) hac₀
    let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc a c)).prod volume
    let u := fun t : ℝ => Set.projIcc 0 (T : ℝ) T.property (t-s)
    let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P (centeredLinearizedHeightKernel ρ)
    let b := fun t x => ∑ j, physicalKSHeightWeight φ₀ hφ (h j) (θ j) t x
    let U := physicalKSHeightSlope φ₀ hφ
    let F := physicalLayerWeakJetCoefficients φ₀ hφ h θ hac
    let J := fun (j : ℕ) (p : ℝ × ℝ) => iteratedDeriv j (V ((s : ℝ)+(u p.1 : ℝ))) p.2
    let E := fun t => ∫ x, (Real.exp (-b t x)*V t x)^2/2
    ∃ C : ℝ × ℝ → ℝ, Continuous C ∧ Integrable (fun p => (C p)^2) μ ∧
      (∀ t ∈ Icc a c, ∀ x, C (t,x) = centeredLinearizedHeightDriftError ρ (U t)
        (fun y => ((h1D1 (P (u t))) y).re) x) ∧
      (∫ p, linearizedHeightWeakJetDensity (F.1 p) (F.2.1 p) (F.2.2.1 p) (F.2.2.2 p)
        (J 0 p) (J 1 p) (J 2 p) ∂μ) +
        (∫ p, Real.exp (-2*F.1 p)*(J 0 p)*C p ∂μ) = E c-E a := by
  dsimp only
  let a := (s : ℝ)+(a₀ : ℝ)
  let c := (s : ℝ)+(c₀ : ℝ)
  have hac : a ≤ c := add_le_add (le_refl _) hac₀
  let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc a c)).prod volume
  let u := fun t : ℝ => Set.projIcc 0 (T : ℝ) T.property (t-s)
  let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P (centeredLinearizedHeightKernel ρ)
  let b := fun t x => ∑ j, physicalKSHeightWeight φ₀ hφ (h j) (θ j) t x
  let U := physicalKSHeightSlope φ₀ hφ
  let A := fun t => deriv (b t)
  let F := physicalLayerWeakJetCoefficients φ₀ hφ h θ hac
  let J := fun (j : ℕ) (p : ℝ × ℝ) => iteratedDeriv j (V ((s : ℝ)+(u p.1 : ℝ))) p.2
  let Y := fun (n : ℕ) t x => Real.exp (-b t x) * (physicalLinearizedHeightCutoff ((n : ℝ)+1) x * V t x)
  let l := fun n : ℕ => -(3*((n : ℝ)+1))
  let r := fun n : ℕ => 3*((n : ℝ)+1)
  let B := fun (n : ℕ) t => ∫ x in l n..r n,
    -((deriv (deriv (Y n t)) x + A t x^2 * Y n t x)^2) +
      (2*A t x*deriv (Y n t) x + deriv (A t) x * Y n t x)^2 +
      deriv (Y n t) x^2 - (A t x*Y n t x)^2 + F.2.2.2 (t,x)*(Y n t x)^2
  let D := fun (n : ℕ) t =>
    let χ := physicalLinearizedHeightCutoff ((n : ℝ)+1)
    ∫ x in l n..r n, (χ x)^2*(Real.exp (-2*b t x) * V t x *
      centeredLinearizedHeightDriftError ρ (U t) (fun y => ((h1D1 (P (u t))) y).re) x)
  let S := fun (n : ℕ) t =>
    let χ := physicalLinearizedHeightCutoff ((n : ℝ)+1)
    ∫ x in l n..r n, Real.exp (-2*b t x) * χ x * V t x *
      linearizedHeightCutoffSource χ (V t) (U t) x
  let E := fun t => ∫ x, (Real.exp (-b t x)*V t x)^2/2
  let Eχ := fun (n : ℕ) t => ∫ x in l n..r n, (Y n t x)^2/2
  let main := ∫ p, linearizedHeightWeakJetDensity (F.1 p) (F.2.1 p) (F.2.2.1 p) (F.2.2.2 p)
    (J 0 p) (J 1 p) (J 2 p) ∂μ
  obtain ⟨hBi,hBlim⟩ := hP.regularized_layer_cutoff_bulk_tendsto φ₀ hφ s T hs P₀ P ρ hcρ hρ a₀ c₀ hac₀ h θ hh
  obtain ⟨hSi,hSlim⟩ := hP.regularized_layer_cutoff_error_tendsto φ₀ hφ s T hs P₀ P ρ hcρ hρ a₀ c₀ hac₀ h θ hh hθ
  obtain ⟨C,hC,hC₂,hCe,hDi,hDlim⟩ := hP.regularized_layer_commutator_cutoff_tendsto φ₀ hφ s T hs
    P₀ P ρ ε hcρ hρ hρ₀ hm hε a₀ c₀ ha₀ hac₀ h θ hh hθ
  refine ⟨C,hC,hC₂,hCe,?_⟩
  let drift := ∫ p, Real.exp (-2*F.1 p)*(J 0 p)*C p ∂μ
  change main+drift = E c-E a
  change ∀ n, IntervalIntegrable (B n) volume a c at hBi
  change ∀ n, IntervalIntegrable (S n) volume a c at hSi
  change ∀ n, IntervalIntegrable (D n) volume a c at hDi
  change Tendsto (fun n => ∫ t in a..c, B n t) atTop (𝓝 main) at hBlim
  change Tendsto (fun n => ∫ t in a..c, D n t) atTop (𝓝 drift) at hDlim
  change Tendsto (fun n => ∫ t in a..c, S n t) atTop (𝓝 0) at hSlim
  have haLim : Tendsto (fun n : ℕ => Eχ n a) atTop (𝓝 (E a)) :=
    hP.regularized_layer_cutoff_trace_tendsto φ₀ hφ s T hs P₀ P ρ hcρ hρ a₀ h θ hh hθ
  have hcLim : Tendsto (fun n : ℕ => Eχ n c) atTop (𝓝 (E c)) :=
    hP.regularized_layer_cutoff_trace_tendsto φ₀ hφ s T hs P₀ P ρ hcρ hρ c₀ h θ hh hθ
  have hFinite (n : ℕ) : (∫ t in a..c, B n t) + (∫ t in a..c, D n t) +
      (∫ t in a..c, S n t) = Eχ n c-Eχ n a := by
    have hR : 0 < (n : ℝ)+1 := by positivity
    have he := hP.regularized_layer_cutoff_consolidated_rectangle φ₀ hφ s T hs P₀ P ρ ε hcρ hρ hρ₀ hm hε
      a₀ c₀ ha₀ hac₀ h θ hh hR
    change (∫ t in a..c, B n t+D n t+S n t) = Eχ n c-Eχ n a at he
    rw [intervalIntegral.integral_add ((hBi n).add (hDi n)) (hSi n),
      intervalIntegral.integral_add (hBi n) (hDi n)] at he
    exact he
  have hlim := ((hBlim.add hDlim).add hSlim).congr hFinite
  exact tendsto_nhds_unique (by simpa only [add_zero] using hlim) (hcLim.sub haLim)


end KS.Stability
