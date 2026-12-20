import KS.Stability.PhysicalSpace.ActualFiniteLayerSpatialSum
import KS.Stability.PhysicalSpace.ActualFiniteDeepPropagationMass
import KS.Stability.Estimates.LayeredMaterial

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators

namespace KS.Stability

noncomputable def PhysicalFiniteHeightLayer.bareObservation {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) (p s₀ t x : ℝ) : ℝ :=
  finiteClippedEnvelopeGap (physicalKSGalileanHeight φ hφ j.speed j.epoch)
    j.hab j.huv j.age (t,x+p*(t-s₀)-j.speed*(t-j.epoch))

noncomputable def PhysicalFiniteHeightLayer.observedGeometry {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) (p s₀ t x : ℝ) : ℝ :=
  finiteClippedEnvelopeGeometry (physicalKSGalileanHeight φ hφ j.speed j.epoch)
    j.hab j.huv j.age (t,x+p*(t-s₀)-j.speed*(t-j.epoch))

theorem PhysicalFiniteHeightLayer.bareObservation_deriv_bound {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) (p s₀ t x : ℝ) :
    |deriv (j.bareObservation p s₀ t) x| ≤ 2*(j.L : ℝ) := by
  let C : NNReal := ⟨2*(j.L : ℝ),by positivity⟩
  let y := fun x => x+p*(t-s₀)-j.speed*(t-j.epoch)
  have hc : LipschitzWith C (j.bareObservation p s₀ t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x₁ x₂
    have H := finiteClippedEnvelopeGap_space_lipschitz
      (physicalKSGalileanHeight φ hφ j.speed j.epoch) j.hab j.huv j.hAge j.L.coe_nonneg
      j.spaceLip t (y x₁) (y x₂)
    rw [show y x₁-y x₂=x₁-x₂ by dsimp [y]; ring] at H
    rw [Real.dist_eq,Real.dist_eq]
    change |finiteClippedEnvelopeGap (physicalKSGalileanHeight φ hφ j.speed j.epoch) j.hab j.huv j.age (t,y x₁)-
      finiteClippedEnvelopeGap (physicalKSGalileanHeight φ hφ j.speed j.epoch) j.hab j.huv j.age (t,y x₂)| ≤
        (2*(j.L : ℝ))*|x₁-x₂|
    exact H
  have H := norm_deriv_le_of_lipschitz (x₀ := x) hc
  rw [Real.norm_eq_abs] at H
  change |deriv (j.bareObservation p s₀ t) x| ≤ (C : ℝ)
  exact H

/-- The slope of the actual total weight is the sum of the actual
finite-gap slopes, with no division by a layer's weight. -/
theorem physicalFiniteObservedLayers_material_slope {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (p s₀ t c d x : ℝ) (ht : 0 < t)
    (htI : ∀ i, t ∈ Icc (j i).a (j i).b)
    (hBuf : ∀ i y, y ∈ Icc c d →
      y+p*(t-s₀)-(j i).speed*(t-(j i).epoch) ∈
        Ioo ((j i).u+4*(j i).age*((j i).L : ℝ)) ((j i).v-4*(j i).age*((j i).L : ℝ)))
    (hx : x ∈ Icc c d) :
    deriv (fun y => ∑ i,(j i).observe p s₀ y t) x =
      (∑ i,(j i).θ*deriv ((j i).bareObservation p s₀ t) x)/2 := by
  obtain ⟨_,hB,_,_⟩ := physicalFiniteObservedLayers_local_weight j p s₀ t c d ht htI hBuf
  rw [hB x hx]
  have hD (i : Fin n) : deriv (fun y => (j i).observe p s₀ y t) x =
      ((j i).θ/2)*deriv ((j i).bareObservation p s₀ t) x :=
    deriv_const_mul_field ((j i).θ/2)
  simp_rw [hD]
  rw [div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Apply the one finite-layer material reserve to the actual total
spatial slope and the same unmollified moving primitive. The complete
geometric reserve remains untouched. -/
theorem IsPhysicalLinearizedHeight.actual_finite_layers_joint_material_payment
    {n : ℕ} (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T,H1))
    (_hP : IsPhysicalLinearizedHeight φ hφ s T P₀ P) (t₀ : TimeInterval T)
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (p s₀ c d x : ℝ) (χ : ℝ → ℝ)
    (ht : 0 < (s : ℝ)+(t₀ : ℝ)) (htI : ∀ i, (s : ℝ)+(t₀ : ℝ) ∈ Icc (j i).a (j i).b)
    (hBuf : ∀ i y, y ∈ Icc c d →
      y+p*((s : ℝ)+(t₀ : ℝ)-s₀)-(j i).speed*((s : ℝ)+(t₀ : ℝ)-(j i).epoch) ∈
        Ioo ((j i).u+4*(j i).age*((j i).L : ℝ)) ((j i).v-4*(j i).age*((j i).L : ℝ)))
    (hx : x ∈ Icc c d) (hθ : ∀ i, 0 ≤ (j i).θ)
    {C₄ C₂ k : ℝ} (h₄ : 0 ≤ C₄) (h₂ : 0 ≤ C₂)
    (hBudget : C₄*(2 : ℝ)^2*(∑ i,(j i).θ*((j i).L : ℝ)^(2/3 : ℝ))^3 +
      4*C₂*(∑ i,(j i).θ)*k^2 ≤ 2) :
    let t := (s : ℝ)+(t₀ : ℝ)
    let B := fun y => ∑ i,(j i).observe p s₀ y t
    let A := deriv B x
    let Dmat := ∑ i,(j i).θ*(deriv ((j i).bareObservation p s₀ t) x)^2
    let G := ∑ i,(j i).θ/2*((j i).observedGeometry p s₀ t x)
    let Y := Real.exp (-B x)*χ x*physicalLinearizedHeightGalileanValue s T P p s₀ (t,x)
    (-(Dmat/4)-G+(C₄*A^4+C₂*k^2*A^2))*Y^2 ≤ (-(Dmat/8)-G)*Y^2 := by
  dsimp only
  let t := (s : ℝ)+(t₀ : ℝ)
  let dₓ := fun i => deriv ((j i).bareObservation p s₀ t) x
  let G := ∑ i,(j i).θ/2*((j i).observedGeometry p s₀ t x)
  rw [physicalFiniteObservedLayers_material_slope j p s₀ t c d x ht htI hBuf hx]
  have H := layeredMaterial_joint_absorption (C := (2 : ℝ)) (G := G) Finset.univ
    (fun i => (j i).θ) dₓ (fun i => ((j i).L : ℝ))
    (fun i _ => hθ i) (fun i _ => (j i).L.coe_nonneg)
    (fun i _ => (j i).bareObservation_deriv_bound p s₀ t x) h₄ h₂ hBudget
  exact mul_le_mul_of_nonneg_right H (sq_nonneg _)


end KS.Stability
