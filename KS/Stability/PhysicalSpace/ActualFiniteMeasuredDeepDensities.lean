import KS.Stability.PhysicalSpace.ActualObservedLayerBoundedFields
import KS.Stability.PhysicalSpace.ActualFiniteDeepPropagationMass
import KS.Stability.PhysicalSpace.ActualNormalizedCutoffFourier
import KS.Stability.Estimates.MovingActualGeometricCoefficient

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators

namespace KS.Stability

/-- The measured first derivative of the same total finite ancestor
weight, using only the actual finite gap slopes. -/
noncomputable def physicalFiniteJointSlopeRep {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (p s₀ : ℝ) (z : ℝ × ℝ) : ℝ :=
  (∑ i,(j i).θ*deriv ((j i).bareObservation p s₀ z.1) z.2)/2

/-- The second derivative uses one physical slope across the finite
sum and the genuine open-gap indicators. -/
noncomputable def physicalFiniteJointCurvatureRep {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (p s₀ : ℝ) (z : ℝ × ℝ) : ℝ :=
  ∑ i,(j i).θ/2*(if 0 < (j i).bareObservation p s₀ z.1 z.2 then
    deriv (physicalKSHeightSlope φ hφ z.1) (z.2+p*(z.1-s₀))+1/(j i).age else 0)

set_option maxHeartbeats 320000 in
/-- Both sides of the actual deep-column payment have integrable
representatives on the receiving box. Their curvature is measured
using the true common slope, so the estimate can be integrated first
on spatial slices without requiring classical second derivatives
at changes of envelope contact. -/
theorem physicalFiniteObservedLayers_deep_densities_integrable
    {n : ℕ} {φ : H1} {hφ} (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
    (i₀ : Fin n) (p s₀ u v l r c : ℝ) (hu : 0 < u)
    (hWin : ∀ t ∈ Icc u v, ∀ i, t ∈ Icc (j i).a (j i).b)
    (s T : ℝ≥0) (P : C(TimeInterval T,H1)) (χ : ℝ → ℝ) (hχ : Continuous χ) :
    let S := Icc u v ×ˢ Icc l r
    let B := fun z : ℝ × ℝ => ∑ i,(j i).observe p s₀ z.2 z.1
    let D := fun z : ℝ × ℝ => ∑ i,(j i).θ*(deriv ((j i).bareObservation p s₀ z.1) z.2)^2
    let G := fun z : ℝ × ℝ => ∑ i,(j i).θ/2*((j i).observedGeometry p s₀ z.1 z.2)
    let G₀ := fun z : ℝ × ℝ => (j i₀).θ/2*((j i₀).observedGeometry p s₀ z.1 z.2)
    let Y := fun z : ℝ × ℝ =>
      Real.exp (-B z)*χ z.2*physicalLinearizedHeightGalileanValue s T P p s₀ z
    BoundedMeasurableOnRect S (fun z =>
      (-(D z/4)-G z+(513*(physicalFiniteJointSlopeRep j p s₀ z)^4+
        34*(physicalFiniteJointCurvatureRep j p s₀ z)^2))*(Y z)^2) ∧
    BoundedMeasurableOnRect S (fun z => (-(D z/8)-(G z-G₀ z)-c)*(Y z)^2) := by
  dsimp only
  let S := Icc u v ×ˢ Icc l r
  let B := fun z : ℝ × ℝ => ∑ i,(j i).observe p s₀ z.2 z.1
  let q := fun z : ℝ × ℝ => deriv (physicalKSHeightSlope φ hφ z.1) (z.2+p*(z.1-s₀))
  let Y := fun z : ℝ × ℝ =>
    Real.exp (-B z)*χ z.2*physicalLinearizedHeightGalileanValue s T P p s₀ z
  let C₁ := physicalFiniteJointSlopeRep j p s₀
  let C₂ := physicalFiniteJointCurvatureRep j p s₀
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hB : Continuous B := continuous_finsetSum _ (fun i _ => (j i).observe_joint_continuous p s₀)
  have hY : Continuous Y := ((Real.continuous_exp.comp hB.neg).mul (hχ.comp continuous_snd)).mul
    (physicalLinearizedHeightGalileanValue_continuous s T P p s₀)
  have hY₂ := BoundedMeasurableOnRect.continuousOn hS (hY.pow 2)
  have hD₁ (i : Fin n) := (j i).observedGapSlope_bounded p s₀ S
  have hGi (i : Fin n) : BoundedMeasurableOnRect S (fun z => (j i).observedGeometry p s₀ z.1 z.2) :=
    (j i).observedGeometry_bounded p s₀ (fun z hz => hWin z.1 hz.1 i)
  have hGi' (i : Fin n) := (BoundedMeasurableOnRect.const ((j i).θ/2)).mul (hGi i)
  have hG := BoundedMeasurableOnRect.finset_sum Finset.univ _ (fun i _ => hGi' i)
  have hG₀ := hGi' i₀
  have hD₂ (i : Fin n) : BoundedMeasurableOnRect S
      (fun z => (j i).θ*(deriv ((j i).bareObservation p s₀ z.1) z.2)^2) :=
    (BoundedMeasurableOnRect.const ((j i).θ)).mul
      (((hD₁ i).mul (hD₁ i)).congr (fun _ _ => (pow_two _).symm))
  have hD := BoundedMeasurableOnRect.finset_sum Finset.univ _ (fun i _ => hD₂ i)
  have h₁ := (BoundedMeasurableOnRect.finset_sum Finset.univ _
    (fun i _ => (BoundedMeasurableOnRect.const ((j i).θ)).mul (hD₁ i))).mul
      (BoundedMeasurableOnRect.const (1/2))
  have hC₁ : BoundedMeasurableOnRect S C₁ := h₁.congr (by
    intro z _
    unfold C₁ physicalFiniteJointSlopeRep
    simp only [div_eq_mul_inv,one_mul])
  have hq : ContinuousOn q S := by
    have H := physicalKS_slope_joint_jet φ hφ 1 (by decide)
    have hMap : Continuous (fun z : ℝ × ℝ => (z.1,z.2+p*(z.1-s₀))) := by fun_prop
    have hMaps : MapsTo (fun z : ℝ × ℝ => (z.1,z.2+p*(z.1-s₀))) S
        (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
      fun z hz => ⟨hu.trans_le hz.1.1,mem_univ _⟩
    change ContinuousOn ((fun z : ℝ × ℝ => deriv (physicalKSHeightSlope φ hφ z.1) z.2) ∘
      (fun z : ℝ × ℝ => (z.1,z.2+p*(z.1-s₀)))) S
    simpa only [iteratedDeriv_one] using H.comp hMap.continuousOn hMaps
  have hQ := BoundedMeasurableOnRect.of_continuousOn_compact hS hq
  have hC₂i (i : Fin n) : BoundedMeasurableOnRect S (fun z =>
      (j i).θ/2*(if 0 < (j i).bareObservation p s₀ z.1 z.2 then q z+1/(j i).age else 0)) := by
    let E := {z : ℝ × ℝ | 0 < (j i).bareObservation p s₀ z.1 z.2}
    have hE : MeasurableSet E := ((j i).bareObservation_continuous p s₀).measurable measurableSet_Ioi
    have hB := ((BoundedMeasurableOnRect.const ((j i).θ/2)).mul
      ((hQ.add (BoundedMeasurableOnRect.const (1/(j i).age))).indicator hE))
    apply hB.congr
    intro z _
    by_cases hz : 0 < (j i).bareObservation p s₀ z.1 z.2
    · have h : z ∈ E := hz
      simp only [indicator_of_mem h,hz,ite_true]
    · have h : z ∉ E := hz
      simp only [indicator_of_notMem h,hz,ite_false]
  have hC₂ : BoundedMeasurableOnRect S C₂ :=
    BoundedMeasurableOnRect.finset_sum Finset.univ _ (fun i _ => hC₂i i)
  have hC₁₂ : BoundedMeasurableOnRect S (fun z => (C₁ z)^2) := (hC₁.mul hC₁).congr (fun _ _ => (pow_two _).symm)
  have hC₁₄ : BoundedMeasurableOnRect S (fun z => (C₁ z)^4) := (hC₁₂.mul hC₁₂).congr (fun _ _ => by ring)
  have hC₂₂ : BoundedMeasurableOnRect S (fun z => (C₂ z)^2) := (hC₂.mul hC₂).congr (fun _ _ => (pow_two _).symm)
  have hF := (((hD.mul (BoundedMeasurableOnRect.const (1/4))).neg.sub hG).add
    (((BoundedMeasurableOnRect.const 513).mul hC₁₄).add
      ((BoundedMeasurableOnRect.const 34).mul hC₂₂))).mul hY₂
  have hJ := (((hD.mul (BoundedMeasurableOnRect.const (1/8))).neg.sub (hG.sub hG₀)).sub
    (BoundedMeasurableOnRect.const c)).mul hY₂
  exact ⟨hF.congr (by intro z _; simp only [div_eq_mul_inv,one_mul,Pi.pow_apply,Y,B,C₁,C₂]),
    hJ.congr (by intro z _; simp only [div_eq_mul_inv,one_mul,Pi.pow_apply,Y,B])⟩


end KS.Stability
