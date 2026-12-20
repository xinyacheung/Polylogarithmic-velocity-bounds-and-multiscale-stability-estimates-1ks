import KS.Stability.DeepWings.ActualWingPlatformFields
import KS.Stability.Reverse.JointLocalShortFootSource

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- The actual W2 foot source is paid at the two real contact points,
using the same short-age finite envelope that enters the variance. -/
theorem PhysicalFiniteHeightLayer.wing_actual_foot_error_of_contact {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) {t x E : ℝ} (ap : 0<j.a)
    (ht : t∈Icc j.a j.b) (Lp : 0<j.L)
    (buffer : ∀ y,|y-x|≤4*j.age*(j.L:ℝ) →
      y∈Ioo (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ))) :
    let H := physicalKSGalileanHeight φ hφ j.speed j.epoch
    (∀ y∈Ioo (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ)),
      (∃ w,∀ z∈Icc j.u j.v,H t y+w*(z-y)-(z-y)^2/(2*j.age)≤H t z) →
      |j.ownLinearError (t,y)|≤E) →
    |j.ownFootError (t,x)|≤E := by
  intro H source
  let f := finiteClippedEnvelopeGap H j.hab j.huv j.age
  let l := x-gapRayLength f (-1) (t,x)
  let r := x+gapRayLength f 1 (t,x)
  let w := (x-l)/(r-l)
  have both := finiteClippedEnvelopeFeet_bounds j.hab j.huv j.hAge j.L.coe_nonneg
    (t:=t) (x:=x) ht j.spaceLip
  have P : 0≤4*j.age*(j.L:ℝ) := by have A := j.hAge; positivity
  have ll := buffer l (abs_le.mpr ⟨by linarith only [both.1.1],
    by linarith only [both.1.2,P]⟩)
  have rr := buffer r (abs_le.mpr ⟨by linarith only [both.2.1,P],
    by linarith only [both.2.2]⟩)
  have bbuf (y : ℝ) (hy : |y-x|≤4*j.age*(j.L:ℝ)) : y∈Icc
      (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ)) :=
    Ioo_subset_Icc_self (buffer y hy)
  have zeros := j.wing_actual_foot_span ap ht Lp bbuf
  have contact (y : ℝ) (hy : y∈Ioo (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ)))
      (eq : f (t,y)=0) : |j.ownLinearError (t,y)|≤E := by
    have T := finiteClippedEnvelopeGap_eq_buffer j.hab j.huv j.hAge j.L.coe_nonneg ht
      (Ioo_subset_Icc_self hy) (j.spaceLip t ht)
    change f (t,y)=H t y-twoFootEnvelopeIn (H t) j.age j.u j.v y at T
    rw [eq] at T
    have e : twoFootEnvelopeIn (H t) j.age j.u j.v y=H t y :=
      (sub_eq_zero.mp T.symm).symm
    obtain ⟨p,_,support⟩ := twoFootEnvelopeIn_has_supporting_parabola j.huv j.hAge Lp
      (j.spaceLip t ht) (Ioo_subset_Icc_self hy)
      (hasDerivAt_physicalKSGalileanHeight_space φ hφ j.speed j.epoch t y (ap.trans_le ht.1))
    rw [e] at support
    exact source y hy ⟨p,support⟩
  have bc₁ := contact l ll zeros.2.2.1
  have bc₂ := contact r rr zeros.2.2.2
  have wl : l≤x := both.1.2
  have wr : x≤r := both.2.1
  have hw : w∈Icc (0:ℝ) 1 := by
    rcases lt_or_eq_of_le (wl.trans wr) with hh|hh
    · exact ⟨div_nonneg (sub_nonneg.mpr wl) (sub_nonneg.mpr hh.le),
        (div_le_one (sub_pos.mpr hh)).2 (sub_le_sub_right wr _)⟩
    · have eq : r-l=0 := sub_eq_zero.mpr hh.symm
      exact ⟨by simp only [w,eq,div_zero,le_refl],by simp [w,eq]⟩
  change |(1-w)*j.ownLinearError (t,l)+w*j.ownLinearError (t,r)|≤E
  calc
    _ ≤ |(1-w)*j.ownLinearError (t,l)|+|w*j.ownLinearError (t,r)| := abs_add_le _ _
    _ ≤ (1-w)*E+w*E := by
      rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hw.2),abs_of_nonneg hw.1]
      exact add_le_add (mul_le_mul_of_nonneg_left bc₁ (sub_nonneg.mpr hw.2))
        (mul_le_mul_of_nonneg_left bc₂ hw.1)
    _ = _ := by ring

end KS.Stability
