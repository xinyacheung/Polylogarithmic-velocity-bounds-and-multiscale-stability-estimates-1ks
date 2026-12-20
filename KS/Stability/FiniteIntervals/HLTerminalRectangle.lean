import KS.Stability.FiniteIntervals.HLTrueMeanCurrent
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability
/-- A terminal trace, represented by a time cutoff vanishing at zero,
is paid by the source on the actual finite rectangle. The spatial flux
vanishes on the two true test endpoints. -/
theorem finite_HL_terminal_rectangle {F G f g w : ℝ → ℝ → ℝ} {M C : ℝ}
    (cf : ContinuousOn (Function.uncurry f) (Icc (0:ℝ) 2 ×ˢ Icc (-1:ℝ) 1))
    (cg : ContinuousOn (Function.uncurry g) (Icc (0:ℝ) 2 ×ˢ Icc (-1:ℝ) 1))
    (cw : ContinuousOn (Function.uncurry w) (Icc (0:ℝ) 2 ×ˢ Icc (-1:ℝ) 1))
    (ft : ∀ t∈Icc (0:ℝ) 2,∀ x∈Icc (-1:ℝ) 1,HasDerivAt (fun a => F a x) (f t x) t)
    (gx : ∀ t∈Icc (0:ℝ) 2,∀ x∈Icc (-1:ℝ) 1,HasDerivAt (G t) (g t x) x)
    (zero : ∀ x∈Icc (-1:ℝ) 1,F 0 x=0) (edge : ∀ t∈Icc (0:ℝ) 2,G t 1=G t (-1))
    (cost : ∀ t∈Icc (0:ℝ) 2,∀ x∈Icc (-1:ℝ) 1, f t x≤g t x+M*w t x+C) :
    (∫ x in (-1:ℝ)..1,F 2 x)≤M*(∫ t in (0:ℝ)..2,∫ x in (-1:ℝ)..1,w t x)+4*C := by
  let μ := (volume.restrict (Ioc (0:ℝ) 2)).prod (volume.restrict (Ioc (-1:ℝ) 1))
  have ab : (0:ℝ)≤2 := by norm_num
  have lh : (-1:ℝ)≤1 := by norm_num
  obtain ⟨If,Tf,_,_⟩ := finite_HL_rectangle_integrals ab lh f cf
  obtain ⟨Ig,_,Xg,Pg⟩ := finite_HL_rectangle_integrals ab lh g cg
  obtain ⟨Iw,_,_,Pw⟩ := finite_HL_rectangle_integrals ab lh w cw
  have tval (x : ℝ) (hx : x∈Icc (-1:ℝ) 1) : (∫ t in (0:ℝ)..2,f t x)=F 2 x := by
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht =>
      ft t (by rwa [uIcc_of_le ab] at ht) x hx) (Tf x hx)
    rwa [zero x hx,sub_zero] at H
  have xval (t : ℝ) (ht : t∈Icc (0:ℝ) 2) : (∫ x in (-1:ℝ)..1,g t x)=0 := by
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx =>
      gx t ht x (by rwa [uIcc_of_le lh] at hx)) (Xg t ht)
    rwa [edge t ht,sub_self] at H
  have Fend : (∫ z,f z.1 z.2 ∂μ)=∫ x in (-1:ℝ)..1,F 2 x := by
    calc
      _ = ∫ x in (-1:ℝ)..1,∫ t in (0:ℝ)..2,f t x := by
        simp only [intervalIntegral.integral_of_le ab,intervalIntegral.integral_of_le lh]
        exact integral_prod_symm _ If
      _ = _ := intervalIntegral.integral_congr (fun x hx => tval x (by rwa [uIcc_of_le lh] at hx))
  have Gzero : (∫ z,g z.1 z.2 ∂μ)=0 := by
    rw [Pg]
    calc
      _ = ∫ t in (0:ℝ)..2,(0:ℝ) := intervalIntegral.integral_congr (fun t ht => xval t (by rwa [uIcc_of_le ab] at ht))
      _ = 0 := by simp
  have A : ∀ᵐ z ∂μ, f z.1 z.2≤g z.1 z.2+M*w z.1 z.2+C := by
    dsimp only [μ]; rw [Measure.prod_restrict,←Measure.volume_eq_prod]
    exact (ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)).mpr (Filter.Eventually.of_forall
      (fun z hz => cost z.1 ⟨hz.1.1.le,hz.1.2⟩ z.2 ⟨hz.2.1.le,hz.2.2⟩))
  have H := integral_mono_ae If ((Ig.add (Iw.const_mul M)).add (integrable_const C)) A
  have ig' : Integrable (fun z : ℝ × ℝ => g z.1 z.2) μ := Ig
  have iw' : Integrable (fun z : ℝ × ℝ => M*w z.1 z.2) μ := Iw.const_mul M
  have comb : Integrable (fun z : ℝ × ℝ => g z.1 z.2+M*w z.1 z.2) μ := ig'.add iw'
  change (∫ z,f z.1 z.2 ∂μ)≤∫ z,g z.1 z.2+M*w z.1 z.2+C ∂μ at H
  rw [integral_add comb (integrable_const C),integral_add ig' iw',
    integral_const_mul,integral_const,smul_eq_mul] at H
  change _≤(∫ z,g z.1 z.2 ∂μ)+M*(∫ z,w z.1 z.2 ∂μ)+μ.real univ*C at H
  have volume4 : μ.real univ=4 := by
    dsimp [μ,Measure.real]
    rw [←univ_prod_univ,Measure.prod_prod,Measure.restrict_apply_univ,Measure.restrict_apply_univ,Real.volume_Ioc,Real.volume_Ioc]
    norm_num
  rwa [Fend,Gzero,zero_add,Pw,volume4] at H
end KS.Stability
