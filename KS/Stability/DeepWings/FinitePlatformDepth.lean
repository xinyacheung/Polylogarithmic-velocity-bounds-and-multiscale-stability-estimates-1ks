import KS.Stability.DeepWings.FinitePlatformGeometry
import KS.Stability.DeepWings.FiniteEnvelopeTransport
import Mathlib.Analysis.Calculus.MeanValue
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- On the same finite wing, the true chord length and the actual
gap velocity give the local height storage. This starts at the true
zero gap of the measurable foot and uses no laboratory velocity. -/
theorem PhysicalFiniteHeightLayer.wing_platform_depth {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) {t x m S B K : ℝ} (ap : 0<j.a)
    (ht : t∈Ioo j.a j.b) (Lp : 0<j.L) (Bp : 0≤B)
    (buffer : ∀ y,|y-x|≤4*j.age*(j.L:ℝ) →
      y∈Ioo (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ)))
    (lip : ∀ y∈Ioo j.u j.v,∀ z∈Ioo j.u j.v,
      |physicalKSGalileanVelocity φ hφ j.speed j.epoch t y-
        physicalKSGalileanVelocity φ hφ j.speed j.epoch t z|≤K*|y-z|) :
    let H := physicalKSGalileanHeight φ hφ j.speed j.epoch
    let U := physicalKSGalileanVelocity φ hφ j.speed j.epoch
    let f := finiteClippedEnvelopeGap H j.hab j.huv j.age
    let l := x-gapRayLength f (-1) (t,x)
    let r := x+gapRayLength f 1 (t,x)
    |U t l-m|≤S → |U t r-m|≤S →
    (∀ y∈Icc l x,|deriv (fun z => f (t,z)) y|≤B) →
    f (t,x)≤2*j.age*S*B := by
  intro H U f l r vl vr vel
  have ti := Ioo_subset_Icc_self ht
  have ⟨_,span,zl,_⟩ := j.wing_actual_foot_span ap ti Lp (fun y hy => Ioo_subset_Icc_self (buffer y hy))
  change f (t,l)=0 at zl
  change r-l=j.age*(U t l-U t r) at span
  have p := j.hAge
  have feet := finiteClippedEnvelopeFeet_bounds j.hab j.huv j.hAge j.L.coe_nonneg
    (t:=t) (x:=x) ti j.spaceLip
  have hl : l≤x := feet.1.2
  have hr : x≤r := feet.2.1
  have room (y : ℝ) (hy : y∈Icc l x) : y∈Ioo (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ)) :=
    buffer y (abs_le.mpr ⟨by linarith only [feet.1.1,hy.1],by linarith only [hy.2,show 0≤4*j.age*(j.L:ℝ) from by have H := j.hAge; positivity]⟩)
  have old (y : ℝ) (_ : y∈Ioo j.u j.v) := hasDerivAt_physicalKSGalileanHeight_space φ hφ
    j.speed j.epoch t y (ap.trans ht.1)
  have dder (y : ℝ) (hy : y∈Icc l x) : DifferentiableAt ℝ (fun z => f (t,z)) y := by
    have H := (finiteTwoFoot_wing_transport j.huv j.hAge j.L.coe_nonneg
      (j.spaceLip t ti) old lip y (room y hy)).2.1
    apply (H.congr_of_eventuallyEq ?_).differentiableAt
    filter_upwards [Ioo_mem_nhds (room y hy).1 (room y hy).2] with z hz
    exact finiteClippedEnvelopeGap_eq_buffer j.hab j.huv j.hAge j.L.coe_nonneg ti
      (Ioo_subset_Icc_self hz) (j.spaceLip t ti)
  have growth : |f (t,x)-f (t,l)|≤B*|x-l| :=
    Convex.norm_image_sub_le_of_norm_deriv_le dder
      (fun y hy => by rw [Real.norm_eq_abs]; exact vel y hy)
      (convex_Icc l x) ⟨le_rfl,hl⟩ ⟨hl,le_rfl⟩
  have drop : U t l-U t r≤2*S := by linarith only [(abs_le.mp vl).2,(abs_le.mp vr).1]
  rw [zl,sub_zero,abs_of_nonneg (sub_nonneg.mpr hl)] at growth
  calc
    _ ≤ |f (t,x)| := le_abs_self _
    _ ≤ B*(x-l) := growth
    _ ≤ B*(r-l) := mul_le_mul_of_nonneg_left (sub_le_sub_right hr _) Bp
    _ ≤ _ := by
      rw [span,show 2*j.age*S*B=B*(j.age*(2*S)) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left drop p.le) Bp

end KS.Stability
