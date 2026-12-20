import KS.Stability.FiniteIntervals.HLTrueMeanCurrent
open Set MeasureTheory Filter
namespace KS.Stability
/-- Each derivative of the actual test has zero integral on the original
product measure, by the two true time faces and two true spatial walls. -/
theorem local_test_rectangle_zero_currents {a b l h : ℝ} (ab : a≤b) (lh : l≤h)
    (K T X : ℝ→ℝ→ℝ)
    (ct : ContinuousOn (Function.uncurry T) (Icc a b ×ˢ Icc l h))
    (cx : ContinuousOn (Function.uncurry X) (Icc a b ×ˢ Icc l h))
    (dt : ∀ t∈Icc a b,∀ x∈Icc l h,HasDerivAt (fun s => K s x) (T t x) t)
    (dx : ∀ t∈Icc a b,∀ x∈Icc l h,HasDerivAt (K t) (X t x) x)
    (faces : ∀ x∈Icc l h,K b x=K a x) (walls : ∀ t∈Icc a b,K t h=K t l) :
    let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc l h))
    Integrable (Function.uncurry T) μ ∧ Integrable (Function.uncurry X) μ ∧
      (∫ z,T z.1 z.2 ∂μ)=0 ∧ (∫ z,X z.1 z.2 ∂μ)=0 := by
  intro μ
  obtain ⟨it,ts,_,_⟩ := finite_HL_rectangle_integrals ab lh T ct
  obtain ⟨ix,_,xs,_⟩ := finite_HL_rectangle_integrals ab lh X cx
  refine ⟨it,ix,?_,?_⟩
  · change (∫ z,Function.uncurry T z ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc l h))))=0
    rw [integral_prod_symm _ it]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=l) (b:=h))] with x hx
    have xloc := mem_Icc_of_Ioc hx
    rw [←intervalIntegral.integral_of_le ab]
    have F := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => dt t ((uIcc_of_le ab) ▸ ht) x xloc) (ts x xloc)
    simpa only [faces x xloc,sub_self,Function.uncurry_def,Pi.zero_apply] using F
  · change (∫ z,Function.uncurry X z ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc l h))))=0
    rw [integral_prod _ ix]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=a) (b:=b))] with t ht
    have tloc := mem_Icc_of_Ioc ht
    rw [←intervalIntegral.integral_of_le lh]
    have F := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => dx t tloc x ((uIcc_of_le lh) ▸ hx)) (xs t tloc)
    simpa only [walls t tloc,sub_self,Function.uncurry_def,Pi.zero_apply] using F
end KS.Stability
