import KS.Stability.Localization.LateBoxMasses
open Set MeasureTheory Filter
namespace KS.Stability
/-- Fixed-band spatial smoothing of a true space-time field. Uniform
fourth-power translation estimates are needed only on the kernel support. -/
theorem local_fourth_mollification {Z H : Type*} [MeasurableSpace Z] [MeasurableSpace H]
    (μ : Measure Z) [SFinite μ] (π : Measure H) [IsProbabilityMeasure π]
    (u : Z → ℝ) (shift : Z → H → ℝ) (K : ℝ)
    (slices : ∀ᵐ z ∂μ,Integrable (shift z) π)
    (joint : Integrable (fun p : Z × H => (u p.1-shift p.1 p.2)^4) (μ.prod π))
    (_meas : AEStronglyMeasurable (fun z => (u z-∫ h,shift z h ∂π)^4) μ)
    (increment : ∀ᵐ h ∂π,(∫ z,(u z-shift z h)^4 ∂μ)≤K) :
    (∫ z,(u z-∫ h,shift z h ∂π)^4 ∂μ)≤K := by
  let f := fun p : Z × H => (u p.1-shift p.1 p.2)^4
  have slice := joint.prod_right_ae
  have bound : ∀ᵐ z ∂μ,(u z-∫ h,shift z h ∂π)^4≤∫ h,f (z,h) ∂π := by
    filter_upwards [slices,slice] with z hz hi
    let d := fun h => u z-shift z h
    have hd : Integrable d π := (integrable_const _).sub hz
    let m := ∫ h,d h ∂π
    have slope (h : H) : m^4+(4*m^3)*(d h-m)≤(d h)^4 := by
      nlinarith only [mul_nonneg (sq_nonneg (d h-m)) (add_nonneg (sq_nonneg (d h+m)) (mul_nonneg (by norm_num : (0:ℝ)≤2) (sq_nonneg m)))]
    have j := integral_mono ((integrable_const (m^4)).add ((hd.sub (integrable_const m)).const_mul (4*m^3))) hi slope
    change (∫ h,m^4+(4*m^3)*(d h-m) ∂π)≤∫ h,f (z,h) ∂π at j
    have lin : Integrable (fun h => (4*m^3)*(d h-m)) π := (hd.sub (integrable_const m)).const_mul _
    rw [integral_add (integrable_const (m^4)) lin,integral_const_mul,
      integral_sub (f:=d) (g:=fun _ => m) hd (integrable_const m)] at j
    simp only [integral_const,probReal_univ,one_smul,show (∫ h,d h ∂π)=m from rfl,sub_self,mul_zero,add_zero] at j
    have hm : m=u z-∫ h,shift z h ∂π := by
      dsimp only [m,d]; rw [integral_sub (integrable_const _) hz]; simp
    rwa [hm] at j
  have L := integral_mono_of_nonneg (μ:=μ) (Eventually.of_forall fun z => by positivity : ∀ᵐ z ∂μ,0≤(u z-∫ h,shift z h ∂π)^4)
    joint.integral_prod_left bound
  change (∫ z,(u z-∫ h,shift z h ∂π)^4 ∂μ)≤∫ z,∫ h,f (z,h) ∂π ∂μ at L
  rw [←integral_prod f joint,integral_prod_symm f joint] at L
  exact L.trans ((integral_mono_ae joint.integral_prod_right (integrable_const K) increment).trans_eq (by simp))

end KS.Stability
