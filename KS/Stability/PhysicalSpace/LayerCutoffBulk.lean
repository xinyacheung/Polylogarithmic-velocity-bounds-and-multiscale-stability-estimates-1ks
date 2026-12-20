import KS.Stability.PhysicalSpace.LayerWeakJetCoefficients
import KS.Stability.PhysicalSpace.LinearizedHeightRegularizedWindowL2
import KS.Stability.PhysicalSpace.LinearizedHeightWeakJetLimit
import KS.Stability.PhysicalSpace.LinearizedHeightCutoffJetProduct

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology

namespace KS.Stability

set_option maxHeartbeats 1250000 in
/-- The bulk of the rectangle identity, including its material term,
converges on the actual fixed-kernel trajectory to the full-line
weak jet form. The temporal endpoints are handled separately. -/
theorem IsPhysicalLinearizedHeight.regularized_layer_cutoff_bulk_tendsto {k : ℕ}
    (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0) (hs : 0 < s)
    (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) (ρ : Schwartz)
    (hcρ : HasCompactSupport (ρ : ℝ → ℂ)) (hρ : ∀ x, (ρ x).im = 0)
    (a₀ c₀ : TimeInterval T) (hac₀ : (a₀ : ℝ) ≤ c₀)
    (h θ : Fin k → ℝ) (hh : ∀ j, 0 < h j) :
    let a := (s : ℝ) + (a₀ : ℝ)
    let c := (s : ℝ) + (c₀ : ℝ)
    let hac : a ≤ c := add_le_add (le_refl _) hac₀
    let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P
      (centeredLinearizedHeightKernel ρ)
    let b := fun t x => ∑ j, physicalKSHeightWeight φ₀ hφ (h j) (θ j) t x
    let A := fun t => deriv (b t)
    let F := physicalLayerWeakJetCoefficients φ₀ hφ h θ hac
    let m := fun p : ℝ × ℝ => F.2.2.2 p
    let J := fun p : ℝ × ℝ => iteratedDeriv 0
      (V ((s : ℝ) + (Set.projIcc 0 (T : ℝ) T.property (p.1-s) : ℝ))) p.2
    let J₁ := fun p : ℝ × ℝ => iteratedDeriv 1
      (V ((s : ℝ) + (Set.projIcc 0 (T : ℝ) T.property (p.1-s) : ℝ))) p.2
    let J₂ := fun p : ℝ × ℝ => iteratedDeriv 2
      (V ((s : ℝ) + (Set.projIcc 0 (T : ℝ) T.property (p.1-s) : ℝ))) p.2
    let S := fun (n : ℕ) t =>
      let R := (n : ℝ)+1
      let Y := fun t x => Real.exp (-b t x) * (physicalLinearizedHeightCutoff R x * V t x)
      ∫ x in -(3*R)..3*R,
        -((deriv (deriv (Y t)) x + A t x^2 * Y t x)^2) +
        (2*A t x*deriv (Y t) x + deriv (A t) x * Y t x)^2 +
        deriv (Y t) x^2 - (A t x*Y t x)^2 + m (t,x)*(Y t x)^2
    (∀ n, IntervalIntegrable (S n) volume a c) ∧
      Tendsto (fun n => ∫ t in a..c, S n t) atTop (𝓝 (∫ p, linearizedHeightWeakJetDensity (F.1 p) (F.2.1 p) (F.2.2.1 p)
        (F.2.2.2 p) (J p) (J₁ p) (J₂ p)
          ∂((volume.restrict (Ioc a c)).prod (volume : Measure ℝ)))) := by
  dsimp only
  let a := (s : ℝ)+(a₀ : ℝ)
  let c := (s : ℝ)+(c₀ : ℝ)
  have hac : a ≤ c := add_le_add (le_refl _) hac₀
  have ha : 0 < a := add_pos_of_pos_of_nonneg hs a₀.property.1
  let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc a c)).prod volume
  let b := fun t x => ∑ j, physicalKSHeightWeight φ₀ hφ (h j) (θ j) t x
  let V := linearizedHeightRegularizedValue φ₀ hφ s T P₀ P
    (centeredLinearizedHeightKernel ρ)
  let u := fun t : ℝ => Set.projIcc 0 (T : ℝ) T.property (t-s)
  let v := fun (p : ℝ × ℝ) (i : Fin 3) =>
    iteratedDeriv (i : ℕ) (V ((s : ℝ)+(u p.1 : ℝ))) p.2
  let F := physicalLayerWeakJetCoefficients φ₀ hφ h θ hac
  let K := fun (p : ℝ × ℝ) (w : Fin 3 → ℝ) =>
    linearizedHeightWeakJetDensity (F.1 p) (F.2.1 p) (F.2.2.1 p) (F.2.2.2 p)
      (w 0) (w 1) (w 2)
  have hv (i : Fin 3) : Measurable (fun p => v p i) :=
    (hP.regularized_jet_joint_continuous φ₀ hφ s T P₀ P ρ hcρ (i : ℕ)).measurable
  have hv₂ (i : Fin 3) : Integrable (fun p => (v p i)^2) μ :=
    hP.regularized_jet_window_sq_integrable φ₀ hφ s T P₀ P ρ hcρ hρ (i : ℕ) a c
  obtain ⟨hbM,hAM,hA₁M,hmM⟩ := physicalLayerWeakJetCoefficients_measurable φ₀ hφ h θ hh ha hac
  obtain ⟨B,hB,hcap⟩ := physicalLayerWeakJetCoefficients_ae_bounded φ₀ hφ h θ hh ha hac
  obtain ⟨hI, hlim⟩ := linearizedHeightWeakJetDensity_cutoff_tendsto μ Prod.snd
    measurable_snd v hv hv₂ F.1 F.2.1 F.2.2.1 F.2.2.2 hbM hAM hA₁M hmM hB hcap
  let S := fun (n : ℕ) t =>
    let R := (n : ℝ)+1
    let A := fun t => deriv (b t)
    let Y := fun t x => Real.exp (-b t x) * (physicalLinearizedHeightCutoff R x * V t x)
    ∫ x in -(3*R)..3*R,
      -((deriv (deriv (Y t)) x + A t x^2 * Y t x)^2) +
      (2*A t x*deriv (Y t) x + deriv (A t) x * Y t x)^2 +
      deriv (Y t) x^2 - (A t x*Y t x)^2 + F.2.2.2 (t,x)*(Y t x)^2
  let G := fun n p => K p (linearizedHeightCutoffJet ((n : ℝ)+1) p.2 (v p))
  have hs (n : ℕ) (t : ℝ) (ht : t ∈ Ioc a c) : S n t = ∫ x, G n (t,x) := by
    let R := (n : ℝ)+1
    have hR : 0 < R := by dsimp [R]; positivity
    let χ := physicalLinearizedHeightCutoff R
    let Y := fun t x => Real.exp (-b t x) * (χ x * V t x)
    have htI : t ∈ Icc a c := ⟨ht.1.le,ht.2⟩
    have htp : 0 < t := ha.trans_le htI.1
    have htime : (s : ℝ)+(u t : ℝ) = t := by
      have hu : t - (s : ℝ) ∈ Icc 0 (T : ℝ) := by
        exact ⟨by linarith [htI.1,a₀.property.1], by linarith [htI.2,c₀.property.2]⟩
      have he : (u t : ℝ) = t-(s : ℝ) := congrArg Subtype.val
        (Set.projIcc_of_mem (a := (0 : ℝ)) (b := (T : ℝ)) T.property hu)
      linarith only [he]
    have hV₄ : ContDiff ℝ 4 (V t) := by
      have hv := hP.regularizedValue_contDiff_four φ₀ hφ s T P₀ P ρ hcρ (u t)
      change ContDiff ℝ 4 (fun x => V ((s : ℝ)+(u t : ℝ)) x) at hv
      rw [htime] at hv
      exact hv
    obtain ⟨hb,_,C,hA⟩ := physicalKSLayerWeight_spatial φ₀ hφ h θ hh htp
    let W := fun x => χ x * V t x
    have hW : ContDiff ℝ 2 W :=
      ((physicalLinearizedHeightCutoff_smooth R).mul hV₄).of_le (by decide)
    obtain ⟨hCoeff,hν⟩ := physicalLayerWeakJetCoefficients_on_window φ₀ hφ h θ hh ha hac htI
    have hspace := linearizedHeight_conjugation_integral_with_slope_rep (b t) W
      (fun x => F.2.2.2 (t,x)) (fun x => F.2.2.1 (t,x))
      hb hA hW hν (-(3*R)) (3*R) (by linarith)
    change (∫ x in -(3*R)..3*R, _) = ∫ x, G n (t,x)
    rw [hspace]
    rw [intervalIntegral.integral_of_le (show -(3*R) ≤ 3*R by linarith)]
    calc
      _ = ∫ x in Ioc (-(3*R)) (3*R), G n (t,x) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro x _
        have hvJ : v (t,x) = fun j : Fin 3 => iteratedDeriv (j : ℕ) (V t) x := by
          funext j
          dsimp only [v]
          rw [htime]
        have hWj := linearizedHeightCutoffJet_eq_spatial_jet R (V t)
          (hV₄.of_le (by decide)) x
        obtain ⟨hb_eq,hA_eq,_⟩ := hCoeff x
        change F.1 (t,x) = b t x at hb_eq
        change F.2.1 (t,x) = deriv (b t) x at hA_eq
        dsimp only [G,K]
        rw [hvJ,hWj,hb_eq,hA_eq]
        have hD₂ : iteratedDeriv 2 W = deriv (deriv W) := by
          rw [show (2 : ℕ) = 1+1 by decide, iteratedDeriv_succ, iteratedDeriv_one]
        change _ = linearizedHeightWeakJetDensity (b t x) (deriv (b t) x)
          (F.2.2.1 (t,x)) (F.2.2.2 (t,x)) (iteratedDeriv 0 W x) (iteratedDeriv 1 W x)
          (iteratedDeriv 2 W x)
        simp only [iteratedDeriv_zero, iteratedDeriv_one, hD₂]
      _ = _ := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        dsimp only [G,K]
        rw [linearizedHeightCutoffJet_eq_zero_outside hR x hx]
        simp [linearizedHeightWeakJetDensity]
  change (∀ n, IntervalIntegrable (S n) volume a c) ∧
    Tendsto (fun n => ∫ t in a..c, S n t) atTop _
  refine ⟨?_,?_⟩
  · intro n
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hac).mpr
    exact (hI n).integral_prod_left.congr
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => (hs n t ht).symm)
  · refine hlim.congr' (Eventually.of_forall fun n => ?_)
    change (∫ p, G n p ∂μ) = ∫ t in a..c, S n t
    rw [integral_prod _ (hI n),intervalIntegral.integral_of_le hac]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht => (hs n t ht).symm


end KS.Stability
