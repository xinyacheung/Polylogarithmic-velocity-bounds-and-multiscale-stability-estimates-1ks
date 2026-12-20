import KS.Stability.DeepWings.FinitePlatformVariance

open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- The measured variance used for the true flank time derivative is
integrable on the same closed physical rectangle. A platform can be
merely measurable and is not differentiated. -/
theorem PhysicalFiniteHeightLayer.wing_actual_variance_is_integrable {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) {a b c d M : ℝ} (ap : 0<j.a)
    (lo : j.a≤a) (hi : b≤j.b) (ab : a≤b) (cd : c≤d) (Mp : 0≤M)
    (m : ℝ→ℝ) (mm : Measurable m) (mcap : ∀ t∈Icc a b,|m t|≤M)
    (ζ : ℝ → ℝ → ℝ) (ζc : ContinuousOn (Function.uncurry ζ) (Icc a b ×ˢ Icc c d)) :
    let U := physicalKSGalileanVelocity φ hφ j.speed j.epoch
    IntervalIntegrable (fun t=>∫ y in c..d,ζ t y*(U t y-m t)^2) volume a b := by
  intro U
  let D := Icc a b ×ˢ Icc c d
  let A := fun p : ℝ×ℝ=>ζ p.1 p.2*(U p.1 p.2-m p.1)^2
  have cmp : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have inc : D⊆Icc j.a j.b ×ˢ (univ : Set ℝ) :=
    fun p hp=>⟨⟨lo.trans hp.1.1,hp.1.2.trans hi⟩,mem_univ _⟩
  have Uc := (j.ownVelocity_continuousOn ap).mono inc
  have ub : BoundedMeasurableOnRect D (Function.uncurry U) :=
    BoundedMeasurableOnRect.of_continuousOn_compact cmp Uc
  have zb : BoundedMeasurableOnRect D (Function.uncurry ζ) :=
    BoundedMeasurableOnRect.of_continuousOn_compact cmp ζc
  have mb : BoundedMeasurableOnRect D (fun p=>m p.1) :=
    ⟨_,mm.comp measurable_fst,fun _ _=>rfl,M,Mp,fun p hp=>mcap _ hp.1⟩
  have pb : BoundedMeasurableOnRect D A :=
    zb.mul (((ub.sub mb).mul (ub.sub mb)).congr (by intro p _; simp only [pow_two,Function.uncurry_def]))
  have hi := pb.integrable_on_restricted_product cmp
    (show Ioc a b ×ˢ Ioc c d⊆D from Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ab).mpr
    (by simpa only [IntegrableOn,intervalIntegral.integral_of_le cd] using hi.integral_prod_left)

end KS.Stability
