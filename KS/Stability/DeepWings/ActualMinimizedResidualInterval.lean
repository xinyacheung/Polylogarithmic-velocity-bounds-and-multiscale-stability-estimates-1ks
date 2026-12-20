import KS.Stability.DeepWings.ActualMinimizedResidualPayment
import KS.Stability.DeepWings.ActualShapePayment

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- Integrated curvature of the same actually selected phase on an
isolation interval. The true residual and shell are charged on the
physical profile. The derivative of the selected phase is not used. -/
theorem actual_deep_wing_minimized_residual_interval (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {a b c d W M κ : ℝ} (ab : a≤b) (cd : c≤d) (ap : 0<a)
    (ψ : ℝ→ℝ→ℝ) (S : ℝ→ℝ→ℝ→ℝ) (ξ : ℝ→ℝ)
    (B : ℝ→ℝ→ℝ) (m m₁ a₁ z₁ rank err : ℝ→ℝ) (Kwin Kslice : ℝ≥0)
    (i : ℝ) :
    let U := physicalKSHeightSlope φ hφ
    let ζ := fun t x => (ψ t x)^2
    let F := fun q t x=>ζ t x*(U t x-S q t x)^2/2
    let G := fun q t=>∫ x in c..d,F q t x
    let E := fun t=>sInf (range (fun q=>G q t))
    let V := fun t x=>U t x-S (ξ t) t x
    let Y := fun t=>ψ t*V t
    let C := fun t=>∫ x in c..d,(iteratedDeriv 2 (Y t) x)^2
    let cut := fun t x => 6*(deriv (ψ t) x)^2*(deriv (V t) x)^2-
      ((deriv (ψ t) x)^2+4*deriv (ψ t) x*iteratedDeriv 3 (ψ t) x+
        3*(iteratedDeriv 2 (ψ t) x)^2)*(V t x)^2
    let shell := fun t x=>deriv (ζ t) x*(V t x)^2*((S (ξ t) t x-z₁ t)/2+V t x/3)-
      ζ t x*V t x*(m₁ t+a₁ t*B t x)+ζ t x*V t x*
        (-iteratedDeriv 4 (S (ξ t) t) x-iteratedDeriv 2 (S (ξ t) t) x-
          (S (ξ t) t x-m t)*deriv (S (ξ t) t) x)
    ContinuousOn (ζ a) (Icc c d) → (∫ x in c..d,ζ a x)≤W →
    ContinuousOn (S i a) (Icc c d) → (∀ x∈Icc c d,|U a x-S i a x|≤M) →
    IntervalIntegrable C volume a b → IntervalIntegrable err volume a b →
    (∀ t∈Icc a b,BddBelow (range (fun q=>G q t))) →
    (∀ q,LipschitzOnWith Kwin (G q) (Icc a b)) →
    (∀ᵐ t ∂volume.restrict (Ioc a b),t∈Ioo a b →
      ContDiff ℝ 4 (ψ t) ∧ ContDiff ℝ 4 (S (ξ t) t) ∧ Continuous (B t) ∧
      (∀ x∈({c,d} : Set ℝ),∀ j<4,iteratedDeriv j (ψ t) x=0) ∧
      (∀ x∈Icc c d,HasDerivAt (fun s=>ζ s x) (-z₁ t*deriv (ζ t) x) t) ∧
      (∀ x∈Icc c d,HasDerivAt (fun s=>S (ξ t) s x) (m₁ t+a₁ t*B t x) t) ∧
      ContinuousOn (Function.uncurry (F (ξ t))) (Ioo a b ×ˢ Icc c d) ∧
      ContinuousOn (fun x=>(-z₁ t*deriv (ζ t) x)*(V t x)^2/2+
        ζ t x*V t x*(-iteratedDeriv 4 (U t) x-iteratedDeriv 2 (U t) x-
          U t x*deriv (U t) x-(m₁ t+a₁ t*B t x))) (Icc c d) ∧
      (∀ x∈Icc c d,LipschitzOnWith Kslice (fun s=>F (ξ t) s x) (Ioo a b)) ∧
      E t=G (ξ t) t ∧
      (∫ x in c..d,ζ t x*V t x*deriv (S (ξ t) t) x)=0 ∧
      κ*C t≤(∫ x in c..d,(iteratedDeriv 2 (Y t) x)^2+
        deriv (S (ξ t) t) x*(Y t x)^2/2)+rank t ∧
      rank t+(∫ x in c..d,(deriv (Y t) x)^2+cut t x+shell t x)≤err t) →
    κ*(∫ t in a..b,C t)≤M^2*W/2+(∫ t in a..b,err t) := by
  intro U ζ F G E V Y C cut shell ζ₀ width init cap cI eI below lip phys
  have E_L : LipschitzOnWith Kwin E (Icc a b) :=
    actual_deep_wing_phase_inf_lipschitz φ hφ a b c d Kwin ζ S below lip
  have E_AC := (show LipschitzOnWith Kwin E (uIcc a b) by rwa [uIcc_of_le ab]).absolutelyContinuousOnInterval
  have dif : ∀ᵐ t ∂volume.restrict (Ioc a b),t∈uIcc a b → DifferentiableAt ℝ E t :=
    ae_restrict_of_ae E_AC.ae_differentiableAt
  have hno : ∀ᵐ t : ℝ,t≠b := by
    apply ae_iff.mpr
    classical
    simpa only [not_not,ofPred_eq_eq_singleton] using measure_singleton (μ:=(volume : Measure ℝ)) b
  have pay : ∀ᵐ t ∂volume.restrict (Ioc a b),deriv E t+κ*C t≤err t := by
    filter_upwards [phys,dif,ae_restrict_of_ae hno,ae_restrict_mem measurableSet_Ioc] with t hp hd hn ht
    have H : t∈Ioo a b := ⟨ht.1,lt_of_le_of_ne ht.2 hn⟩
    obtain ⟨ps,sc,bc,ends,dz,ds,fc,gc,slip,touch,phase,spec,price⟩ := hp H
    have fix : ζ t=ψ t*ψ t := by
      funext x
      exact pow_two _
    have bound := actual_deep_wing_minimized_residual_payment φ hφ ap cd H
      (ψ t) ps ζ fix S (ξ t) sc (B t) bc (m t) (m₁ t) (a₁ t) (z₁ t) κ (rank t) Kslice ends
      (by simpa only [←fix] using dz) ds fc (by simpa only [←fix] using gc) slip
      (fun τ hτ=>below τ (Ioo_subset_Icc_self hτ)) touch (by simpa only [←fix] using phase)
      spec (deriv E t) (hd (by rw [uIcc_of_le ab]; exact Ioc_subset_Icc_self ht)).hasDerivAt
    change deriv E t+κ*C t≤_ at bound
    rw [←fix] at bound
    exact bound.trans price
  exact actual_deep_wing_shape_interval_payment φ hφ ab cd ζ S i Kwin ζ₀
    (by intro t _ x _; exact sq_nonneg _) width init ap cap C err cI eI below lip pay

end KS.Stability
