import KS.Stability.PhysicalSpace.ActualObservedLayerBoundedFields
import KS.Stability.PhysicalSpace.ActualNormalizedCutoffFourier
import KS.Stability.PhysicalSpace.DeepPastPDE
import KS.Stability.PhysicalSpace.ActualPhysicalSpatialJetsMeasurable

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators Topology

namespace KS.Stability

/-- The actual linear height term in a layer's own straight frame. -/
noncomputable def PhysicalFiniteHeightLayer.ownLinearError {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) (z : ℝ × ℝ) : ℝ :=
  physicalKSHeightLinearTerm φ hφ z.1 (z.2+j.speed*(z.1-j.epoch))

/-- The two genuine measurable foot values with the chord interpolation
used in the same layer's material derivative. -/
noncomputable def PhysicalFiniteHeightLayer.ownFootError {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) (z : ℝ × ℝ) : ℝ :=
  let f := finiteClippedEnvelopeGap (physicalKSGalileanHeight φ hφ j.speed j.epoch) j.hab j.huv j.age
  let l := z.2-gapRayLength f (-1) z
  let r := z.2+gapRayLength f 1 z
  let w := (z.2-l)/(r-l)
  (1-w)*j.ownLinearError (z.1,l)+w*j.ownLinearError (z.1,r)

theorem PhysicalFiniteHeightLayer.ownLinearError_bounded_on_rect {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) (c d : ℝ) (ha : 0 < j.a) :
    BoundedMeasurableOnRect (Icc j.a j.b ×ˢ Icc c d) j.ownLinearError := by
  let S := Icc j.a j.b ×ˢ Icc c d
  let x := fun z : ℝ × ℝ => z.2+j.speed*(z.1-j.epoch)
  let C := fun z : ℝ × ℝ => (z.1,x z)
  have hC : Continuous C := continuous_fst.prodMk
    (continuous_snd.add (continuous_const.mul (continuous_fst.sub continuous_const)))
  have hMaps : MapsTo C S (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    fun z hz => ⟨ha.trans_le hz.1.1,mem_univ _⟩
  let q := (fun z : ℝ × ℝ => iteratedDeriv 1 (physicalKSHeightSlope φ hφ z.1) z.2) ∘ C
  let r := (fun z : ℝ × ℝ => iteratedDeriv 3 (physicalKSHeightSlope φ hφ z.1) z.2) ∘ C
  have hq : ContinuousOn q S := (physicalKS_slope_joint_jet φ hφ 1 (by decide)).comp hC.continuousOn hMaps
  have hr : ContinuousOn r S := (physicalKS_slope_joint_jet φ hφ 3 (by decide)).comp hC.continuousOn hMaps
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,hM⟩ : ∃ M : ℝ, M ∈ upperBounds ((fun z => |q z|+|r z|) '' S) :=
    hS.bddAbove_image (hq.abs.add hr.abs)
  refine ⟨j.ownLinearError,physicalKSGalileanLinearError_measurable φ hφ j.speed j.epoch,
    fun _ _ => rfl,max 0 M,le_max_left _ _,?_⟩
  intro z hz
  have ht : 0 < z.1 := ha.trans_le hz.1.1
  have hVal : j.ownLinearError z = -q z-r z := by
    change physicalKSHeightLinearTerm φ hφ z.1 (x z) = -q z-r z
    simp only [q,r,Function.comp_apply,C,iteratedDeriv_one]
    exact physicalKS_height_linear_term_velocity φ hφ ht (x z)
  rw [hVal]
  have H := hM (mem_image_of_mem (fun z => |q z|+|r z|) hz)
  exact ((abs_sub _ _).trans (by simpa only [abs_neg] using H)).trans (le_max_right _ _)

theorem PhysicalFiniteHeightLayer.ownVelocity_continuousOn {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) (ha : 0 < j.a) :
    ContinuousOn (Function.uncurry (physicalKSGalileanVelocity φ hφ j.speed j.epoch))
      (Icc j.a j.b ×ˢ (univ : Set ℝ)) := by
  let S := Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)
  let U := fun z : ℝ × ℝ => physicalKSHeightSlope φ hφ z.1 z.2
  have hU : ContinuousOn U S := by
    have H := continuousOn_iteratedDeriv_globalHeightRepresentativeTime_joint φ hφ 1 (by decide)
    change ContinuousOn (fun z : ℝ × ℝ =>
      2*(iteratedDeriv 1 (fun x => globalHeightRepresentativeTime φ hφ z.1 x) z.2).re) S
    exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn H)
  let C := fun z : ℝ × ℝ => (z.1,z.2+j.speed*(z.1-j.epoch))
  have hC : Continuous C := continuous_fst.prodMk
    (continuous_snd.add (continuous_const.mul (continuous_fst.sub continuous_const)))
  have hMaps : MapsTo C (Icc j.a j.b ×ˢ (univ : Set ℝ)) S :=
    fun z hz => ⟨ha.trans_le hz.1.1,mem_univ _⟩
  exact (hU.comp hC.continuousOn hMaps).sub continuousOn_const

/-- The true chord-foot error is bounded on this receiving box by
the actual linear height term evaluated inside the root foot box. -/
theorem PhysicalFiniteHeightLayer.ownFootError_bounded_on_rect {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) (c d : ℝ) (ha : 0 < j.a)
    (hBuf : Icc c d ⊆ Icc (j.u+4*j.age*(j.L : ℝ)) (j.v-4*j.age*(j.L : ℝ))) :
    BoundedMeasurableOnRect (Icc j.a j.b ×ˢ Icc c d) j.ownFootError := by
  let H := physicalKSGalileanHeight φ hφ j.speed j.epoch
  let f := finiteClippedEnvelopeGap H j.hab j.huv j.age
  let l := fun z : ℝ × ℝ => z.2-gapRayLength f (-1) z
  let r := fun z : ℝ × ℝ => z.2+gapRayLength f 1 z
  let w := fun z : ℝ × ℝ => (z.2-l z)/(r z-l z)
  let S := Icc j.a j.b ×ˢ Icc j.u j.v
  obtain ⟨ef,hef,heq,C,hC,hCe⟩ := j.ownLinearError_bounded_on_rect j.u j.v ha
  obtain ⟨_,hl,hr⟩ := finiteClippedEnvelopeRays_measurable H j.hab j.huv j.hAge j.timeLip j.spaceLip
  have hlm : Measurable l := measurable_snd.sub hl
  have hrm : Measurable r := measurable_snd.add hr
  have hwm : Measurable w := (measurable_snd.sub hlm).div (hrm.sub hlm)
  have hFeet (z : ℝ × ℝ) (hz : z ∈ Icc j.a j.b ×ˢ Icc c d) :
      l z ∈ Icc j.u j.v ∧ r z ∈ Icc j.u j.v ∧ l z ≤ z.2 ∧ z.2 ≤ r z := by
    have F := finiteClippedEnvelopeFeet_bounds j.hab j.huv j.hAge j.L.coe_nonneg
      (t := z.1) (x := z.2) hz.1 j.spaceLip
    have hB := hBuf hz.2
    have hPad : 0 ≤ 4*j.age*(j.L : ℝ) := by have H := j.hAge; positivity
    exact ⟨⟨by linarith only [F.1.1,hB.1],by linarith only [F.1.2,hB.2,hPad]⟩,
      ⟨by linarith only [F.2.1,hB.1,hPad],by linarith only [F.2.2,hB.2]⟩,F.1.2,F.2.1⟩
  have hw (z : ℝ × ℝ) (hz : z ∈ Icc j.a j.b ×ˢ Icc c d) : 0 ≤ w z ∧ w z ≤ 1 := by
    obtain ⟨_,_,hL,hR⟩ := hFeet z hz
    change 0 ≤ (z.2-l z)/(r z-l z) ∧ (z.2-l z)/(r z-l z) ≤ 1
    rcases lt_or_eq_of_le (hL.trans hR) with H|H
    · exact ⟨div_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr H.le),
        (div_le_one (sub_pos.mpr H)).2 (sub_le_sub_right hR _)⟩
    · simp [← H]
  let EF := fun z : ℝ × ℝ => (1-w z)*ef (z.1,l z)+w z*ef (z.1,r z)
  refine ⟨EF,((measurable_const.sub hwm).mul (hef.comp (measurable_fst.prodMk hlm))).add
      (hwm.mul (hef.comp (measurable_fst.prodMk hrm))),?_,C,hC,?_⟩
  · intro z hz
    have hh := hFeet z hz
    change EF z=(1-w z)*j.ownLinearError (z.1,l z)+w z*j.ownLinearError (z.1,r z)
    dsimp only [EF]
    have hl : ef (z.1,l z)=j.ownLinearError (z.1,l z) :=
      heq (show (z.1,l z) ∈ S from ⟨hz.1,hh.1⟩)
    have hr : ef (z.1,r z)=j.ownLinearError (z.1,r z) :=
      heq (show (z.1,r z) ∈ S from ⟨hz.1,hh.2.1⟩)
    rw [hl,hr]
  · intro z hz
    have hh := hFeet z hz
    have hW := hw z hz
    have hL := hCe (z.1,l z) ⟨hz.1,hh.1⟩
    have hR := hCe (z.1,r z) ⟨hz.1,hh.2.1⟩
    change |(1-w z)*j.ownLinearError (z.1,l z)+w z*j.ownLinearError (z.1,r z)| ≤ C
    calc
      _ ≤ |(1-w z)*j.ownLinearError (z.1,l z)|+|w z*j.ownLinearError (z.1,r z)| := abs_add_le _ _
      _ ≤ (1-w z)*C+w z*C := by
        rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hW.2),abs_of_nonneg hW.1]
        exact add_le_add (mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hW.2))
          (mul_le_mul_of_nonneg_left hR hW.1)
      _ = _ := by ring


end KS.Stability
