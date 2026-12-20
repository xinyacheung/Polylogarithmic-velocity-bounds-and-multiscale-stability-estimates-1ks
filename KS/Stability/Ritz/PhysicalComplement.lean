import KS.Stability.Ritz.CompactComplement
import KS.Stability.Ritz.DoublePrimitive
import KS.Stability.Ritz.ComplementBlock
open Set MeasureTheory Filter
namespace KS.Stability
private theorem half_integral_supported (f : ℝ→ℝ) {L:ℝ} (lp:0≤L) (off:∀ x>L,f x=0) :
    (∫ x,f x ∂ritzHalfMeasure)=∫ x in (0:ℝ)..L,f x:=by
  have keep : ∀ x∈(Iic L)ᶜ,f x=0:=fun _ hx=>off _ (lt_of_not_ge hx)
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Iic L) keep,ritzHalfMeasure,
    Measure.restrict_restrict measurableSet_Iic,inter_comm (Iic L) (Ioi 0),Ioi_inter_Iic,intervalIntegral.integral_of_le lp]
/-- The subdiagonal estimate is for the integral operator on the actual
compact cell complement. In particular its rank coefficient is b, while
the price involves only its derivative on that same complement. -/
theorem shock_ritz_physical_complement (V D b g : ℝ→ℝ) (N:ℕ) {h c d:ℝ} (hp:0<h)
    (cp:0<c) (dp:0≤d) (cap:∀ x>0,|D x|≤d)
    (vm:Measurable V) (dm:Measurable D) (gm:Measurable g)
    (gi:MemLp g 2 ritzHalfMeasure) (bi:MemLp (deriv b) 2 ritzHalfMeasure)
    (loc:∀ x≥0,IntervalIntegrable g volume 0 x) (v:IntegrableOn (fun x=>|V x| *x) (Ioi 0)) :
    let μ:=ritzHalfMeasure
    let L:=(N:ℝ)*h
    let A:=(∫ x,|V x| *x ∂μ)+d+(∫ x,(deriv b x)^2 ∂μ)/c
    AbsolutelyContinuousOnInterval b 0 L → (∀ x>L,g x=0) →
    (∀ i<N,(∫ s in (i:ℝ)*h..((i:ℝ)+1)*h,g s)=0) →
    -(h/2)^2*A*(∫ x,(g x)^2 ∂μ)≤
      (∫ x,V x*(∫ s,ritzRamp x s*g s ∂μ)^2 ∂μ)+
      (∫ x,D x*(∫ s,ritzStep x s*g s ∂μ)^2 ∂μ)-(∫ x,b x*g x ∂μ)^2/c:=by
  intro μ L A ac off zero
  let G:=fun x=>∫ s in (0:ℝ)..x,g s
  let S:=fun x=>∫ s,ritzStep x s*g s ∂μ
  have lp : 0≤L:=by dsimp only [L];positivity
  have good : ∀ᵐ x ∂μ,0<x:=ae_restrict_mem measurableSet_Ioi
  obtain ⟨cut,Gm,E⟩:=shock_ritz_compact_complement g N hp gm gi loc off zero
  have sm : Measurable S:=(shock_ritz_halfline_kernel_data g gm loc).2.1.stronglyMeasurable.integral_prod_right'.measurable
  have Sg (x:ℝ) (hx:0≤x) : S x=G x:=(shock_ritz_double_primitive g hx (loc x hx)).1
  have sae : S=ᵐ[μ] G:=good.mono (fun x hx=>Sg x hx.le)
  have ss : MemLp S 2 μ:=Gm.ae_eq sae.symm
  have sl (x:ℝ) (hx:0≤x) : IntervalIntegrable S volume 0 x:=by
    have cg : ContinuousOn G (uIcc 0 x):=intervalIntegral.continuousOn_primitive_interval' (loc _ hx) left_mem_uIcc
    exact (cg.congr (by intro s hs;rw [uIcc_of_le hx] at hs;exact Sg s hs.1)).intervalIntegrable
  have block:=shock_ritz_complement_block V D (deriv b) S vm dm sm sl bi ss v dp cp cap
  have rank : (∫ x,b x*g x ∂μ)= -(∫ x,deriv b x*S x ∂μ):=by
    rw [half_integral_supported _ lp (fun x hx=>by rw [off x hx,mul_zero]),
      half_integral_supported _ lp (fun x hx=>by rw [Sg x (lp.trans hx.le),show G x=0 from cut x hx.le,mul_zero])]
    rw [shock_ritz_projector_flux b g ac (loc L lp) (cut L le_rfl)]
    congr 1;apply intervalIntegral.integral_congr;intro x hx
    rw [uIcc_of_le lp] at hx;change deriv b x*G x=deriv b x*S x;rw [Sg x hx.1]
  have ramp (x:ℝ) (hx:0≤x) : (∫ s,ritzRamp x s*g s ∂μ)=∫ s in (0:ℝ)..x,S s:=by
    rw [(shock_ritz_double_primitive g hx (loc x hx)).2]
    apply intervalIntegral.integral_congr;intro s hs;rw [uIcc_of_le hx] at hs;exact (Sg s hs.1).symm
  have rveq : (∫ x,V x*(∫ s,ritzRamp x s*g s ∂μ)^2 ∂μ)=∫ x,V x*(∫ s in (0:ℝ)..x,S s)^2 ∂μ:=
    integral_congr_ae (good.mono (fun x hx=>by dsimp only;rw [ramp x hx.le]))
  have qeq : (∫ x,(S x)^2 ∂μ)=∫ x,(G x)^2 ∂μ:=integral_congr_ae (sae.mono (fun x h=>congrArg (fun u:ℝ=>u^2) h))
  have V0 : 0≤∫ x,|V x| *x ∂μ:=integral_nonneg_of_ae (good.mono (fun x hx=>mul_nonneg (abs_nonneg _) hx.le))
  have A0 : 0≤A:=by dsimp only [A];positivity
  rw [rank,neg_sq,rveq]
  apply le_trans _ block
  rw [qeq]
  calc
    _ = -A*((h/2)^2*(∫ x,(g x)^2 ∂μ)):=by ring
    _ ≤ _:=mul_le_mul_of_nonpos_left E (neg_nonpos.mpr A0)
end KS.Stability