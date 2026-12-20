import KS.Stability.PhysicalSpace.ActualFiniteMaterialSum
import KS.Stability.PhysicalSpace.ActualFiniteMeasuredDeepDensities
import KS.Stability.Estimates.BoundedRectLp

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators

namespace KS.Stability

/-- A measurable rectangle field can be pulled back along its
actual receiving-frame map. -/
theorem BoundedMeasurableOnRect.comp
    {S D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} (hf : BoundedMeasurableOnRect S f)
    (T : ℝ × ℝ → ℝ × ℝ) (hT : Measurable T) (hMap : MapsTo T D S)
    (hEq : EqOn (f ∘ T) g D) :
    BoundedMeasurableOnRect D g := by
  obtain ⟨F,hF,hEq₀,K,hK,hB⟩ := hf
  exact ⟨F ∘ T,hF.comp hT,
    fun z hz => (hEq₀ (hMap hz)).trans (hEq hz),K,hK,
    fun z hz => (hEq hz) ▸ hB (T z) (hMap hz)⟩

/-- The actual pressure remaining after joining the true physical
transport and time material coefficients. The common linear source,
all feet, the full geometry and the slope squares remain in the
same signed formula. -/
noncomputable def physicalFiniteSignedWeakPressure
    {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (p s₀ : ℝ) (z : ℝ × ℝ) : ℝ :=
  let x := z.2+p*(z.1-s₀)
  let q := deriv (physicalKSHeightSlope φ hφ z.1) x
  let e := physicalKSHeightLinearTerm φ hφ z.1 x
  q/2-∑ i,(j i).θ/2*(e-(j i).observedFootError p s₀ z+
    (j i).observedGeometry p s₀ z.1 z.2+(deriv ((j i).bareObservation p s₀ z.1) z.2)^2/2)

/-- A bounded representative of the signed pressure on the genuine
finite receiving rectangle. Each foot is charged inside its own
true finite layer, rather than at an arbitrary ambient point. -/
theorem physicalFiniteSignedWeakPressure_bounded_on_rect
    {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (p s₀ a b l r : ℝ)
    (ca da : Fin n → ℝ) (ha : 0 < a) (haJ : ∀ i, 0 < (j i).a)
    (ht : ∀ t ∈ Icc a b, ∀ i, t ∈ Icc (j i).a (j i).b)
    (hSide : ∀ i, Icc (ca i) (da i) ⊆
      Icc ((j i).u+4*(j i).age*((j i).L : ℝ)) ((j i).v-4*(j i).age*((j i).L : ℝ)))
    (hBox : ∀ t ∈ Icc a b, ∀ x ∈ Icc l r, ∀ i,
      x+p*(t-s₀)-(j i).speed*(t-(j i).epoch) ∈ Icc (ca i) (da i)) :
    BoundedMeasurableOnRect (Icc a b ×ˢ Icc l r) (physicalFiniteSignedWeakPressure j p s₀) := by
  let S := Icc a b ×ˢ Icc l r
  let X := fun z : ℝ × ℝ => (z.1,z.2+p*(z.1-s₀))
  let q := (fun z : ℝ × ℝ => deriv (physicalKSHeightSlope φ hφ z.1) z.2) ∘ X
  let r₃ := (fun z : ℝ × ℝ => iteratedDeriv 3 (physicalKSHeightSlope φ hφ z.1) z.2) ∘ X
  let e := fun z : ℝ × ℝ => physicalKSHeightLinearTerm φ hφ z.1 (X z).2
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hX : Continuous X := by unfold X; fun_prop
  have hXP : MapsTo X S (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    fun z hz => ⟨ha.trans_le hz.1.1,mem_univ _⟩
  have hqc : ContinuousOn q S := by
    have H := physicalKS_slope_joint_jet φ hφ 1 (by decide)
    simp only [iteratedDeriv_one] at H
    exact H.comp hX.continuousOn hXP
  have hrc : ContinuousOn r₃ S :=
    (physicalKS_slope_joint_jet φ hφ 3 (by decide)).comp hX.continuousOn hXP
  have hq := BoundedMeasurableOnRect.of_continuousOn_compact hS hqc
  have hR := BoundedMeasurableOnRect.of_continuousOn_compact hS hrc
  have he : BoundedMeasurableOnRect S e := by
    apply (hq.neg.sub hR).congr
    intro z hz
    change -q z-r₃ z = physicalKSHeightLinearTerm φ hφ z.1 (X z).2
    exact (physicalKS_height_linear_term_velocity φ hφ (ha.trans_le hz.1.1) (X z).2).symm
  have hFoot (i : Fin n) : BoundedMeasurableOnRect S ((j i).observedFootError p s₀) := by
    let T := fun z : ℝ × ℝ => (z.1,z.2+p*(z.1-s₀)-(j i).speed*(z.1-(j i).epoch))
    have hT : Continuous T := by unfold T; fun_prop
    have hMaps : MapsTo T S (Icc (j i).a (j i).b ×ˢ Icc (ca i) (da i)) :=
      fun z hz => ⟨ht z.1 hz.1 i,hBox z.1 hz.1 z.2 hz.2 i⟩
    exact ((j i).ownFootError_bounded_on_rect (ca i) (da i) (haJ i) (hSide i)).comp
      T hT.measurable hMaps (fun _ _ => rfl)
  have hTerm (i : Fin n) : BoundedMeasurableOnRect S (fun z =>
      (j i).θ/2*(e z-(j i).observedFootError p s₀ z+
        (j i).observedGeometry p s₀ z.1 z.2+(deriv ((j i).bareObservation p s₀ z.1) z.2)^2/2)) := by
    let D := fun z : ℝ × ℝ => deriv ((j i).bareObservation p s₀ z.1) z.2
    have hd := (j i).observedGapSlope_bounded p s₀ S
    have hg : BoundedMeasurableOnRect S (fun z => (j i).observedGeometry p s₀ z.1 z.2) :=
      (j i).observedGeometry_bounded p s₀ (fun z hz => ht z.1 hz.1 i)
    have hD₂ : BoundedMeasurableOnRect S (fun z => (D z)^2/2) :=
      (((hd.mul hd).mul (BoundedMeasurableOnRect.const (1/2)))).congr (by
        intro z _
        change D z*D z*(1/2)=(D z)^2/2
        ring)
    exact (BoundedMeasurableOnRect.const ((j i).θ/2)).mul (((he.sub (hFoot i)).add hg).add hD₂)
  have hq₂ : BoundedMeasurableOnRect S (fun z => q z/2) :=
    (hq.mul (BoundedMeasurableOnRect.const (1/2))).congr (by intro z _; simp only [div_eq_mul_inv,one_mul])
  exact hq₂.sub (BoundedMeasurableOnRect.finset_sum Finset.univ _ (fun i _ => hTerm i))


end KS.Stability
