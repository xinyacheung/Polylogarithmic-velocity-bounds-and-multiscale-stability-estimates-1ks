import KS.Stability.DeepWings.FinitePlatformDepth
import KS.Stability.Reverse.JointLocalEnvelopeDerivative

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- An actually isolated physical wing transfers the finite envelope's
true oscillation to both of the measurable feet in the same W2 density.
It also pays the geometric and storage slots when those feet stay in
the protected enlarged wing. No strong-center assumption is used. -/
theorem PhysicalFiniteHeightLayer.wing_platform_fields_from_oscillation {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) {t x x₀ c d m S J M : ℝ} (ap : 0<j.a)
    (ht : t∈Ioo j.a j.b) (Lp : 0<j.L) (Mp : 0≤M)
    (room : Icc c d⊆Ioo (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ)))
    (buffer : ∀ y,|y-x|≤4*j.age*(j.L:ℝ) → y∈Icc c d) (_center : x₀∈Icc c d)
    (lip : ∀ y∈Ioo j.u j.v,∀ z∈Ioo j.u j.v,
      |physicalKSGalileanVelocity φ hφ j.speed j.epoch t y-
        physicalKSGalileanVelocity φ hφ j.speed j.epoch t z|≤J*|y-z|) :
    let H := physicalKSGalileanHeight φ hφ j.speed j.epoch
    let U := physicalKSGalileanVelocity φ hφ j.speed j.epoch
    let C := twoFootEnvelopeIn (H t) j.age j.u j.v
    let f := finiteClippedEnvelopeGap H j.hab j.huv j.age
    let l := x-gapRayLength f (-1) (t,x)
    let r := x+gapRayLength f 1 (t,x)
    (∀ y∈Icc c d,|deriv C y-m|≤S) →
    (∀ y∈Icc c d,|U t y|≤M) →
    |U t l-m|≤S ∧ |U t r-m|≤S ∧ |deriv C x|≤j.L ∧
    finiteClippedEnvelopeGeometry H j.hab j.huv j.age (t,x)≤S^2/2 ∧
    f (t,x)≤2*j.age*S*(M+j.L) := by
  intro H U C f l r platform amplitude
  have ti := Ioo_subset_Icc_self ht
  have hp := j.hAge
  have pp : 0<4*j.age*(j.L:ℝ) := by positivity
  have br (y : ℝ) (hy : |y-x|≤4*j.age*(j.L:ℝ)) :=
    room (buffer y hy)
  have both := finiteClippedEnvelopeFeet_bounds j.hab j.huv j.hAge j.L.coe_nonneg
    (t:=t) (x:=x) ti j.spaceLip
  have ll : l∈Icc c d := buffer l (abs_le.mpr ⟨by linarith only [both.1.1],
    by linarith only [both.1.2,pp]⟩)
  have rr : r∈Icc c d := buffer r (abs_le.mpr ⟨by linarith only [both.2.1,pp],
    by linarith only [both.2.2]⟩)
  have tx : x∈Icc c d := buffer x (by simpa only [sub_self,abs_zero] using pp.le)
  have hD (y : ℝ) (_ : y∈Ioo j.u j.v) :=
    hasDerivAt_physicalKSGalileanHeight_space φ hφ j.speed j.epoch t y (ap.trans ht.1)
  have cData := finiteTwoFoot_local_slope_lipschitz j.huv j.hAge j.L.coe_nonneg
    (j.spaceLip t ti) hD lip
  have slope (y : ℝ) (hy : y∈Icc c d) :
      HasDerivAt (fun z=>f (t,z)) (U t y-deriv C y) y ∧ |deriv C y|≤j.L := by
    have H := reverse_joint_local_envelope_derivative (H t) (U t) j.huv j.hAge Lp
      (j.spaceLip t ti) hD lip (room hy)
    have h₀ : HasDerivAt (fun z=>f (t,z)) (U t y-deriv C y) y := by
      apply H.1.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds (room hy).1 (room hy).2] with z hz
      exact finiteClippedEnvelopeGap_eq_buffer j.hab j.huv j.hAge j.L.coe_nonneg ti
        (Ioo_subset_Icc_self hz) (j.spaceLip t ti)
    refine ⟨h₀,?_⟩
    have R : |y+j.age*deriv C y-y|≤j.age*(j.L:ℝ) := H.2.2.1
    rw [add_sub_cancel_left,abs_mul,abs_of_pos hp] at R
    exact le_of_mul_le_mul_left R hp
  have bbuf (y : ℝ) (hy : |y-x|≤4*j.age*(j.L:ℝ)) : y∈Icc
      (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ)) :=
    Ioo_subset_Icc_self (br y hy)
  have zeros := j.wing_actual_foot_span ap ti Lp bbuf
  have contact (y : ℝ) (hy : y∈Icc c d) (eq : f (t,y)=0) : deriv C y=U t y := by
    have T := finiteClippedEnvelopeGap_eq_buffer j.hab j.huv j.hAge j.L.coe_nonneg ti
      (Ioo_subset_Icc_self (room hy)) (j.spaceLip t ti)
    have id : C y=H t y := by
      change f (t,y)=H t y-C y at T
      rw [eq] at T
      exact (sub_eq_zero.mp T.symm).symm
    exact (cData.1 y (room hy)).2 id
  have fl : |U t l-m|≤S := by rw [←contact l ll zeros.2.2.1]; exact platform l ll
  have fr : |U t r-m|≤S := by rw [←contact r rr zeros.2.2.2]; exact platform r rr
  refine ⟨fl,fr,(slope x tx).2,j.wing_platform_geometry ap ti Lp bbuf fl fr,?_⟩
  apply j.wing_platform_depth ap ht Lp (add_nonneg Mp j.L.coe_nonneg) br lip fl fr
  intro y hy
  have Y : y∈Icc c d := ⟨ll.1.trans hy.1,hy.2.trans tx.2⟩
  rw [(slope y Y).1.deriv]
  exact (abs_sub _ _).trans (add_le_add (amplitude y Y) (slope y Y).2)

end KS.Stability
