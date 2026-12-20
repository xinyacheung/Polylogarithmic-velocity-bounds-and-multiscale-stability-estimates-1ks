import KS.Stability.PhysicalSpace.ActualFiniteDeepJointPayment
import KS.Stability.PhysicalSpace.ActualFiniteMeasuredDeepDensities
import Mathlib.MeasureTheory.Integral.Prod

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators Topology

namespace KS.Stability

/-- The receiving deep-column payment on the same true unmollified
primitive, with all integrability established from its physical
trajectory and the finite measured layers. -/
theorem physicalKS_finite_deep_spacetime_curvature_payment_measured
    (Q a κ c σ : ℝ) (hQ₀ : 0 ≤ Q)
    (h₀ : 0 < 4/3-a-2*κ) (h₁ : a+2*κ < 4*c/3)
    (h₂ : 2*κ < a) (h₃ : a+2*κ+8*c < 27*σ) :
    ∃ m : ℝ, 1 < m ∧
      ∀ {n : ℕ} (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
        (s T : ℝ≥0) (P₀ : H1) (P : C(TimeInterval T,H1)),
        IsPhysicalLinearizedHeight φ hφ s T P₀ P →
        ∀ (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
          (i₀ : Fin n) (p s₀ l r u v V : ℝ) (χ : ℝ → ℝ),
        Continuous χ → 0 < u → m ≤ V → l ≤ r → (s : ℝ) ≤ u → v ≤ (s : ℝ)+T →
        (∀ t ∈ Icc u v, ∀ i, t ∈ Icc (j i).a (j i).b) →
        (∀ t ∈ Ioo u v, ∀ i x, x ∈ Icc l r →
          x+p*(t-s₀)-(j i).speed*(t-(j i).epoch) ∈
            Ioo ((j i).u+4*(j i).age*((j i).L : ℝ)) ((j i).v-4*(j i).age*((j i).L : ℝ))) →
        (∀ i, 0 ≤ (j i).θ) → (∀ i, 1 ≤ (j i).age) →
        ((j i₀).L : ℝ)=V → (j i₀).θ=V^(-2/3-a) →
        (∑ i,(j i).θ) ≤ 2*V^(-2/3-a) →
        (513 : ℝ)*2^2*(∑ i,(j i).θ*((j i).L : ℝ)^(2/3 : ℝ))^3 ≤ 2 →
        (∀ t ∈ Ioo u v, ∀ x ∈ Ioo l r,
          |deriv (physicalKSHeightSlope φ hφ t) (x+p*(t-s₀))| ≤ Q*V^(4/3 : ℝ)) →
        (∀ t ∈ Ioo u v, ∀ x ∈ Ioo l r,
          (j i₀).age*V^(2-κ)/2 ≤ (j i₀).bareObservation p s₀ t x) →
        let B := fun t x => ∑ i,(j i).observe p s₀ x t
        let D := fun z : ℝ × ℝ => ∑ i,(j i).θ*(deriv ((j i).bareObservation p s₀ z.1) z.2)^2
        let G := fun z : ℝ × ℝ => ∑ i,(j i).θ/2*((j i).observedGeometry p s₀ z.1 z.2)
        let G₀ := fun z : ℝ × ℝ => (j i₀).θ/2*((j i₀).observedGeometry p s₀ z.1 z.2)
        let Y := fun z : ℝ × ℝ =>
          Real.exp (-B z.1 z.2)*χ z.2*physicalLinearizedHeightGalileanValue s T P p s₀ z
        let F := fun z : ℝ × ℝ =>
          (-(D z/4)-G z+(513*(physicalFiniteJointSlopeRep j p s₀ z)^4+34*(physicalFiniteJointCurvatureRep j p s₀ z)^2))*(Y z)^2
        let J := fun z : ℝ × ℝ =>
          (-(D z/8)-(G z-G₀ z)-V^(4/3-a-2*κ)/128)*(Y z)^2
        let μ := (volume.restrict (Ioo u v)).prod (volume.restrict (Ioo l r))
        (∫ z,F z ∂μ) ≤ ∫ z,J z ∂μ := by
  obtain ⟨m,hm,hCut⟩ := physicalKS_finite_deep_joint_curvature_payment Q a κ c σ hQ₀ h₀ h₁ h₂ h₃
  refine ⟨m,hm,?_⟩
  intro n φ hφ s T P₀ P hP j i₀ p s₀ l r u v V χ hχ huPos hV hlr hu hv htI hBuf hθ hAges hL hθ₀ hTheta hLambda hQ hDeep
  dsimp only
  have hS : IsCompact (Icc u v ×ˢ Icc l r) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨hbF,hbJ⟩ := physicalFiniteObservedLayers_deep_densities_integrable j i₀ p s₀ u v l r
    (V^(4/3-a-2*κ)/128) huPos htI s T P χ hχ
  have hF := hbF.integrable_on_restricted_product hS
    (I := Ioo u v) (J := Ioo l r) (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hJ := hbJ.integrable_on_restricted_product hS
    (I := Ioo u v) (J := Ioo l r) (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [integral_prod _ hF,integral_prod _ hJ]
  apply integral_mono_ae hF.integral_prod_left hJ.integral_prod_left
  filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo u v)),
    hF.prod_right_ae,hJ.prod_right_ae] with t ht htF htJ
  have ht₀ : (s : ℝ) < t := hu.trans_lt ht.1
  have htT : t < (s : ℝ)+(T : ℝ) := ht.2.trans_le hv
  let τ : TimeInterval T := ⟨t-(s : ℝ),by linarith only [ht₀],by linarith only [htT]⟩
  have hτ : (s : ℝ)+(τ : ℝ)=t := by dsimp [τ]; ring
  have hPos : 0 < (s : ℝ)+(τ : ℝ) := by
    rw [hτ]
    exact (show 0 ≤ (s : ℝ) from s.property).trans_lt ht₀
  have HH := hCut φ hφ s T P₀ P hP τ j i₀ p s₀ l r V χ hV hlr hPos
    (by simpa only [hτ] using htI t ⟨ht.1.le,ht.2.le⟩)
    (by simpa only [hτ] using hBuf t ht)
    hθ hAges hL hθ₀ hTheta hLambda
    (by simpa only [hτ] using hQ t ht)
    (by simpa only [hτ] using hDeep t ht)
  apply integral_mono_ae htF htJ
  have hCurv := physicalFiniteObservedLayers_total_curvature_ae j p s₀ t l r
    (huPos.trans ht.1) hlr (htI t ⟨ht.1.le,ht.2.le⟩) (hBuf t ht) hθ
  filter_upwards [ae_restrict_of_ae HH,ae_restrict_of_ae hCurv,ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo l r))]
    with x hx hC hx'
  have hSlope := physicalFiniteObservedLayers_material_slope j p s₀ t l r x
    (huPos.trans ht.1) (htI t ⟨ht.1.le,ht.2.le⟩) (hBuf t ht) ⟨hx'.1.le,hx'.2.le⟩
  have hA := hx hx'
  rw [hτ] at hA
  rw [hSlope,(hC hx').1] at hA
  exact hA


end KS.Stability
