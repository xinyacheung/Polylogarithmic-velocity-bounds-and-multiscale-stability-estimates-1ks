import KS.Stability.PhysicalSpace.LinearizedHeightEnergyTimeIntegral

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal

namespace KS.Stability

/-- On any actual physical subwindow, retain the two tested primitive traces
and expose the genuine squared gap slope and chord term in the material slot. -/
theorem IsPhysicalLinearizedHeight.regularized_material_time_traces (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0) (hs : 0 < s)
    (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) (κ : ℝ → Schwartz)
    (a₀ c₀ : TimeInterval T) (hac₀ : (a₀ : ℝ) ≤ c₀)
    {h θ : ℝ} (hh : 0 < h) :
    let a := (s : ℝ) + (a₀ : ℝ)
    let c := (s : ℝ) + (c₀ : ℝ)
    let hac : a ≤ c := add_le_add (le_refl _) hac₀
    let b := physicalKSHeightWeight φ₀ hφ h θ
    let Δ := physicalKSHeightGap φ₀ hφ h
    let U := physicalKSHeightSlope φ₀ hφ
    let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P κ
    ∀ᵐ x : ℝ,
      let Y := fun t => Real.exp (-b t x) * V t x
      let F := fun t => Real.exp (-b t x) * Y t *
        (linearizedHeightWeakRHS φ₀ hφ s T P (κ x) (t - s)).re +
          (U t x * deriv (b t) x - (θ / 2) *
            (physicalKSHeightLinearTerm φ₀ hφ t x - physicalKSFootError φ₀ hφ h hac (t, x) +
              physicalKSFootGeometry φ₀ hφ h hac (t, x) + (deriv (Δ t) x)^2 / 2)) * (Y t)^2
      IntervalIntegrable F volume a c ∧
        (∫ t in a..c, F t) =
          (Real.exp (-b c x) * (schwartzTestL2 (κ x) (h1ToL2 (P c₀))).re)^2 / 2 -
            (Real.exp (-b a x) * (schwartzTestL2 (κ x) (h1ToL2 (P a₀))).re)^2 / 2 := by
  dsimp only
  let a := (s : ℝ) + (a₀ : ℝ)
  let c := (s : ℝ) + (c₀ : ℝ)
  have hac : a ≤ c := add_le_add (le_refl _) hac₀
  have ha : 0 < a := add_pos_of_pos_of_nonneg (by exact_mod_cast hs) a₀.property.1
  let b := physicalKSHeightWeight φ₀ hφ h θ
  let Δ := physicalKSHeightGap φ₀ hφ h
  let U := physicalKSHeightSlope φ₀ hφ
  let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P κ
  have hmat := physicalKSHeightWeight_material_ae φ₀ hφ (θ := θ) hh ha hac
  have hswap := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae hmat
  filter_upwards [physicalKSHeightWeight_ae_regularized_density_time_integral
    φ₀ hφ s T P₀ P κ (θ := θ) hh ha hac, Measure.ae_ae_of_ae_prod hswap] with x hx hmx
  let Y := fun t => Real.exp (-b t x) * V t x
  let F₀ := fun t => Real.exp (-b t x) * Y t *
    (linearizedHeightWeakRHS φ₀ hφ s T P (κ x) (t - s)).re -
      deriv (fun v => b v x) t * (Y t)^2
  let F := fun t => Real.exp (-b t x) * Y t *
    (linearizedHeightWeakRHS φ₀ hφ s T P (κ x) (t - s)).re +
      (U t x * deriv (b t) x - (θ / 2) *
        (physicalKSHeightLinearTerm φ₀ hφ t x - physicalKSFootError φ₀ hφ h hac (t, x) +
          physicalKSFootGeometry φ₀ hφ h hac (t, x) + (deriv (Δ t) x)^2 / 2)) * (Y t)^2
  change IntervalIntegrable F volume a c ∧ _
  have hc : ∀ᵐ t : ℝ, t ≠ c := by
    apply ae_iff.mpr
    classical
    simpa only [not_not, ofPred_eq_eq_singleton] using measure_singleton (μ := (volume : Measure ℝ)) c
  have heq : ∀ᵐ t : ℝ, t ∈ uIoc a c → F₀ t = F t := by
    filter_upwards [hmx, hc] with t ht htne hti
    rw [uIoc_of_le hac] at hti
    have hm := ht ⟨hti.1, lt_of_le_of_ne hti.2 htne⟩
    change deriv (fun v => b v x) t + U t x * deriv (b t) x = (θ / 2) *
      (physicalKSHeightLinearTerm φ₀ hφ t x - physicalKSFootError φ₀ hφ h hac (t, x) +
        physicalKSFootGeometry φ₀ hφ h hac (t, x) + (deriv (Δ t) x)^2 / 2) at hm
    have hd := (eq_sub_of_add_eq hm)
    dsimp only [F₀, F]
    rw [hd]
    ring
  change IntervalIntegrable F₀ volume a c ∧
    (∫ t in a..c, F₀ t) = (Y c)^2 / 2 - (Y a)^2 / 2 at hx
  refine ⟨hx.1.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 heq), ?_⟩
  have htrace := (intervalIntegral.integral_congr_ae heq).symm.trans hx.2
  change (∫ t in a..c, F t) = (Real.exp (-b c x) * V c x)^2 / 2 -
    (Real.exp (-b a x) * V a x)^2 / 2 at htrace
  have hvC : V c x = (schwartzTestL2 (κ x) (h1ToL2 (P c₀))).re :=
    hP.regularizedValue_at φ₀ hφ s T P₀ P κ c₀ x
  have hvA : V a x = (schwartzTestL2 (κ x) (h1ToL2 (P a₀))).re :=
    hP.regularizedValue_at φ₀ hφ s T P₀ P κ a₀ x
  rw [hvC, hvA] at htrace
  exact htrace


end KS.Stability
