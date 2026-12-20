import KS.Stability.PhysicalSpace.ActualFiniteMaterialAbsorption
import KS.Stability.FiniteIntervals.MaterialAtContact
import KS.Stability.Estimates.ProtectedLayerFootPayment

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators

namespace KS.Stability

/-- The exact clipped finite gap used by the finite material law. -/
noncomputable def PhysicalFiniteHeightLayer.finiteGap {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) : ℝ × ℝ → ℝ :=
  finiteClippedEnvelopeGap (physicalKSGalileanHeight φ hφ j.speed j.epoch)
    j.hab j.huv j.age

/-- Feet in the layer's Galilean coordinates, including the contact set. -/
noncomputable def PhysicalFiniteHeightLayer.finiteLeft {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) (t y : ℝ) : ℝ :=
  y-gapRayLength j.finiteGap (-1) (t,y)

noncomputable def PhysicalFiniteHeightLayer.finiteRight {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) (t y : ℝ) : ℝ :=
  y+gapRayLength j.finiteGap 1 (t,y)

noncomputable def PhysicalFiniteHeightLayer.finiteWeight {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) (t y : ℝ) : ℝ :=
  (y-j.finiteLeft t y)/(j.finiteRight t y-j.finiteLeft t y)

private theorem gapRayLength_nonneg (f : ℝ × ℝ → ℝ) (d : ℝ) (z : ℝ × ℝ) :
    0 ≤ gapRayLength f d z := by
  exact Real.sSup_nonneg' ⟨0,Or.inl rfl,le_refl 0⟩

theorem PhysicalFiniteHeightLayer.finiteWeight_mem {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) (t y : ℝ) :
    0 ≤ j.finiteWeight t y ∧ j.finiteWeight t y ≤ 1 := by
  have hl := gapRayLength_nonneg j.finiteGap (-1) (t,y)
  have hr := gapRayLength_nonneg j.finiteGap 1 (t,y)
  unfold finiteWeight finiteLeft finiteRight
  constructor
  · exact div_nonneg (by linarith) (by linarith)
  · by_cases hz : (y+gapRayLength j.finiteGap 1 (t,y))-
        (y-gapRayLength j.finiteGap (-1) (t,y)) = 0
    · rw [hz,div_zero]; norm_num
    · have hp : 0 < (y+gapRayLength j.finiteGap 1 (t,y))-
          (y-gapRayLength j.finiteGap (-1) (t,y)) :=
        lt_of_le_of_ne (by linarith) (Ne.symm hz)
      apply (div_le_one hp).mpr
      linarith

/-- The exact e_c from finiteTwoFoot_ae_prod_material_including_contact,
with its two endpoints returned to the original physical coordinates. -/
noncomputable def PhysicalFiniteHeightLayer.finiteFootSource {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) (t y : ℝ) : ℝ :=
  (1-j.finiteWeight t y)*physicalKSHeightLinearTerm φ hφ t
    (j.finiteLeft t y+j.speed*(t-j.epoch))+
  j.finiteWeight t y*physicalKSHeightLinearTerm φ hφ t
    (j.finiteRight t y+j.speed*(t-j.epoch))

theorem finite_actual_foot_source_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (j : PhysicalFiniteHeightLayer φ hφ) (t y K pₗ pᵣ : ℝ),
      ProtectedActualFootPast φ hφ pₗ t
        (j.finiteLeft t y+j.speed*(t-j.epoch)) K →
      ProtectedActualFootPast φ hφ pᵣ t
        (j.finiteRight t y+j.speed*(t-j.epoch)) K →
      |j.finiteFootSource t y| ≤ C*K^2 := by
  obtain ⟨C,hC,H⟩ := physicalKS_protected_foot_linear_error
  refine ⟨C,hC,?_⟩
  intro φ hφ j t y K pₗ pᵣ hl hr
  exact H φ hφ t _ _ pₗ pᵣ K (j.finiteWeight t y) hl hr
    (j.finiteWeight_mem t y).1 (j.finiteWeight_mem t y).2


/-- At a true contact this is the current residual, not an omitted interface
term. Both ray lengths vanish and the prescribed quotient is zero. -/
theorem PhysicalFiniteHeightLayer.finiteFootSource_at_contact {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) (t y : ℝ)
    (hc : j.finiteGap (t,y)=0) :
    j.finiteFootSource t y =
      physicalKSHeightLinearTerm φ hφ t (y+j.speed*(t-j.epoch)) := by
  obtain ⟨_,_,hr⟩ := finiteClippedEnvelopeGap_contact_zero j.hab j.huv j.hAge
    j.L.coe_nonneg j.spaceLip hc
  have hl : gapRayLength j.finiteGap (-1) (t,y)=0 := hr (-1)
  have hright : gapRayLength j.finiteGap 1 (t,y)=0 := hr 1
  simp [finiteFootSource,finiteWeight,finiteLeft,finiteRight,hl,hright]

/-- The finite material residual on the original common conjugated physical
test. The old scalar layer lemma is instantiated, not reproved. No global
envelope feet, outer amplitude, or bound on the chord interior is assumed. -/
theorem IsPhysicalLinearizedHeight.finite_foot_source_payment :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n : ℕ} (φ : H1)
      (hφ : star (h1ToL2 φ)=h1ToL2 φ) (s T : ℝ≥0)
      (P₀ : H1) (P : C(TimeInterval T,H1)),
      IsPhysicalLinearizedHeight φ hφ s T P₀ P →
      ∀ (t₀ : TimeInterval T) (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
        (p s₀ x : ℝ) (χ : ℝ → ℝ) (K Θ : ℝ) (pₗ pᵣ : Fin n → ℝ),
      let t := (s : ℝ)+(t₀ : ℝ)
      let y := fun i => x+p*(t-s₀)-(j i).speed*(t-(j i).epoch)
      (∀ i,ProtectedActualFootPast φ hφ (pₗ i) t
        ((j i).finiteLeft t (y i)+(j i).speed*(t-(j i).epoch)) K) →
      (∀ i,ProtectedActualFootPast φ hφ (pᵣ i) t
        ((j i).finiteRight t (y i)+(j i).speed*(t-(j i).epoch)) K) →
      (∀ i,0 ≤ (j i).θ) → (∑ i,(j i).θ) ≤ Θ →
      let B := fun z => ∑ i,(j i).observe p s₀ z t
      let Y := Real.exp (-B x)*χ x*physicalLinearizedHeightGalileanValue s T P p s₀ (t,x)
      |(∑ i,(j i).θ*(j i).finiteFootSource t (y i))*Y^2/2| ≤
        (Θ*C*K^2/2)*Y^2 := by
  obtain ⟨C,hC,H⟩ := protected_layer_foot_payment
  refine ⟨C,hC,?_⟩
  intro n φ hφ s T P₀ P _hP t₀ j p s₀ x χ K Θ pₗ pᵣ
  dsimp only
  intro hl hr hθ hsum
  let t := (s : ℝ)+(t₀ : ℝ)
  let y := fun i => x+p*(t-s₀)-(j i).speed*(t-(j i).epoch)
  let B := fun z => ∑ i,(j i).observe p s₀ z t
  let Y := Real.exp (-B x)*χ x*physicalLinearizedHeightGalileanValue s T P p s₀ (t,x)
  simpa only [PhysicalFiniteHeightLayer.finiteFootSource] using
    H φ hφ t K Θ Y
      (fun i => (j i).finiteLeft t (y i)+(j i).speed*(t-(j i).epoch))
      (fun i => (j i).finiteRight t (y i)+(j i).speed*(t-(j i).epoch))
      pₗ pᵣ (fun i => (j i).finiteWeight t (y i)) (fun i => (j i).θ)
      hl hr (fun i => (j i).finiteWeight_mem t (y i)) hθ hsum


end KS.Stability
