import KS.Stability.FiniteIntervals.HLTerminalRectangle
open Set Filter MeasureTheory
namespace KS.Stability
/-- Exact two-endpoint accounting of a finite balance, before dropping
either time trace or paying the source. No outside continuation is used. -/
theorem finite_HL_bulk_flux_balance {a b l h : ℝ} (ab : a≤b) (lh : l≤h)
    (F G f g w : ℝ → ℝ → ℝ)
    (cf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Icc l h))
    (cg : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ Icc l h))
    (cw : ContinuousOn (Function.uncurry w) (Icc a b ×ˢ Icc l h))
    (ft : ∀ t∈Icc a b,∀ x∈Icc l h,HasDerivAt (fun z => F z x) (f t x) t)
    (gx : ∀ t∈Icc a b,∀ x∈Icc l h,HasDerivAt (G t) (g t x) x)
    (edge : ∀ t∈Icc a b,G t h=G t l)
    (law : ∀ t∈Icc a b,∀ x∈Icc l h,f t x=g t x+w t x) :
    (∫ x in l..h,F b x-F a x)=∫ t in a..b,∫ x in l..h,w t x := by
  let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc l h))
  obtain ⟨If,Tf,_,_⟩ := finite_HL_rectangle_integrals ab lh f cf
  obtain ⟨Ig,_,Xg,Pg⟩ := finite_HL_rectangle_integrals ab lh g cg
  obtain ⟨Iw,_,_,Pw⟩ := finite_HL_rectangle_integrals ab lh w cw
  have tval (x : ℝ) (hx : x∈Icc l h) : (∫ t in a..b,f t x)=F b x-F a x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => ft t (by rwa [uIcc_of_le ab] at ht) x hx) (Tf x hx)
  have xval (t : ℝ) (ht : t∈Icc a b) : (∫ x in l..h,g t x)=0 := by
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => gx t ht x (by rwa [uIcc_of_le lh] at hx)) (Xg t ht)
    rwa [edge t ht,sub_self] at H
  have Fend : (∫ z,f z.1 z.2 ∂μ)=∫ x in l..h,F b x-F a x := by
    calc
      _ = ∫ x in l..h,∫ t in a..b,f t x := by
        simp only [intervalIntegral.integral_of_le ab,intervalIntegral.integral_of_le lh]
        exact integral_prod_symm _ If
      _ = _ := intervalIntegral.integral_congr (fun x hx => tval x (by rwa [uIcc_of_le lh] at hx))
  have Gzero : (∫ z,g z.1 z.2 ∂μ)=0 := by
    rw [Pg]
    calc
      _ = ∫ t in a..b,(0:ℝ) := intervalIntegral.integral_congr (fun t ht => xval t (by rwa [uIcc_of_le ab] at ht))
      _ = 0 := by simp
  have A : ∀ᵐ z ∂μ, f z.1 z.2=g z.1 z.2+w z.1 z.2 := by
    dsimp only [μ]; rw [Measure.prod_restrict,←Measure.volume_eq_prod]
    exact (ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)).mpr (Filter.Eventually.of_forall
      (fun z hz => law z.1 ⟨hz.1.1.le,hz.1.2⟩ z.2 ⟨hz.2.1.le,hz.2.2⟩))
  change Integrable (fun z : ℝ×ℝ => g z.1 z.2) μ at Ig
  change Integrable (fun z : ℝ×ℝ => w z.1 z.2) μ at Iw
  calc
    _ = ∫ z,f z.1 z.2 ∂μ := Fend.symm
    _ = ∫ z,g z.1 z.2+w z.1 z.2 ∂μ := integral_congr_ae A
    _ = _ := by rw [integral_add Ig Iw,Gzero,zero_add,Pw]
end KS.Stability