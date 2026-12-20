import KS.Stability.FiniteIntervals.MaterialAtContact
import KS.Stability.FiniteIntervals.EnvelopeLocalSlope

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators

namespace KS.Stability

/-- Both measurable contacts of the finite gap stay within the
Lipschitz-predicted foot box, including at a contact receiver. -/
theorem finiteClippedEnvelopeFeet_bounds {H : ℝ → ℝ → ℝ}
    {a b u v h L t x : ℝ} (hab : a ≤ b) (huv : u ≤ v)
    (hh : 0 < h) (hL : 0 ≤ L)
    (ht : t ∈ Icc a b)
    (hH : ∀ τ ∈ Icc a b, ∀ y ∈ Icc u v, ∀ z ∈ Icc u v,
      |H τ y-H τ z| ≤ L*|y-z|) :
    let f := finiteClippedEnvelopeGap H hab huv h
    let l := x-gapRayLength f (-1) (t,x)
    let r := x+gapRayLength f 1 (t,x)
    l ∈ Icc (x-4*h*L) x ∧ r ∈ Icc x (x+4*h*L) := by
  dsimp only
  let G := fun y => H t (projIcc u v huv y)
  let C := twoFootEnvelope G h
  let f := finiteClippedEnvelopeGap H hab huv h
  have hLip := clipped_height_lipschitz huv hL (hH t ht)
  have he (y : ℝ) : f (t,y)=G y-C y := by
    simp only [f,finiteClippedEnvelopeGap,projIcc_of_mem hab ht,G,C]
  have hC : C x ≤ G x := sub_nonneg.mp (twoFootEnvelope_gap_bound hh hLip x).1
  rcases lt_or_eq_of_le hC with hC | hC
  · obtain ⟨l,r,hl,hr,hcl,hcr,hall,hatt⟩ :=
      twoFootEnvelope_gap_component_feet_of_lipschitz hh hLip hC
    have hSpan := twoFootEnvelope_strict_chord_span hh hLip hl hr hC hatt
    have hLeft : gapRayLength f (-1) (t,x)=x-l := by
      refine gapRayLength_eq_first_contact (sub_nonneg.mpr hl.le) ?_ ?_
      · change f (t,x+(-1)*(x-l))=0
        rw [show x+(-1)*(x-l)=l by ring,he]
        exact sub_eq_zero.mpr hcl.symm
      · intro w hw
        change 0 < f (t,x+(-1)*w)
        rw [he]
        exact sub_pos.mpr (hall _ ⟨by linarith only [hw.2],by linarith only [hw.1,hr]⟩)
    have hRight : gapRayLength f 1 (t,x)=r-x := by
      refine gapRayLength_eq_first_contact (sub_nonneg.mpr hr.le) ?_ ?_
      · change f (t,x+1*(r-x))=0
        rw [show x+1*(r-x)=r by ring,he]
        exact sub_eq_zero.mpr hcr.symm
      · intro w hw
        change 0 < f (t,x+1*w)
        rw [he]
        exact sub_pos.mpr (hall _ ⟨by linarith only [hw.1,hl],by linarith only [hw.2]⟩)
    change x-gapRayLength f (-1) (t,x) ∈ _ ∧ x+gapRayLength f 1 (t,x) ∈ _
    rw [hLeft,hRight]
    exact ⟨⟨by linarith only [hSpan,hr],by linarith only [hl]⟩,
      ⟨by linarith only [hr],by linarith only [hSpan,hl]⟩⟩
  · have h0 : f (t,x)=0 := (he x).trans (sub_eq_zero.mpr hC.symm)
    have hR := (finiteClippedEnvelopeGap_contact_zero hab huv hh hL hH h0).2.2
    change x-gapRayLength f (-1) (t,x) ∈ _ ∧ x+gapRayLength f 1 (t,x) ∈ _
    rw [hR (-1),hR 1,sub_zero,add_zero]
    have hb : 0 ≤ 4*h*L := by positivity
    exact ⟨⟨by linarith only [hb],le_rfl⟩,⟨le_rfl,by linarith only [hb]⟩⟩


end KS.Stability
