import KS.Stability.SeparatedScales.ForwardPhaseKernelMeasurement
import KS.Stability.SeparatedScales.ForwardPhaseFinitePrice
import KS.Stability.SeparatedScales.ForwardPhaseSignedHS
open Complex Set MeasureTheory Filter Metric
namespace KS.Stability.ForwardPhase

theorem finite_inner (ζ:ℂ):
    let μ:=ritzHalfMeasure
    let ν:=μ.prod μ
    (∫ p,realRow ζ p.1*realKernel ζ p*realRow ζ p.2 ∂ν)=(inner6 ζ).re:=by
  intro μ ν
  obtain ⟨rm,km,_,_⟩:=finite_real_norms ζ
  have t:=(tensor_L2 _ (realRow_meas ζ) rm).1
  let F:=fun p:ℝ×ℝ=>realRow ζ p.1*realKernel ζ p*realRow ζ p.2
  have I:Integrable F ν:=(memLp_one_iff_integrable.mp (km.fun_mul (r:=1) t)).congr (Eventually.of_forall (fun p=>by dsimp only [F,tensor];ring))
  have sym (s v:ℝ): F (s,v)=F (v,s):=by dsimp only [F];rw [realKernel_symm ζ s v];ring
  have H:=(symmetric_half_integral F sym I).2
  have good:∀ᵐ s ∂μ,0<s:=ae_restrict_mem measurableSet_Ioi
  have sec (y:ℝ) (yp:0<y):
      (∫ s in Ioi (0:ℝ),rowFun ζ s*rowFun ζ (s+y)*triangular ζ s y)=Complex.ofReal (∫ s in Ioi (0:ℝ),F (s,s+y)):=by
    rw [←integral_complex_ofReal (μ:=volume.restrict (Ioi (0:ℝ)))];apply integral_congr_ae;filter_upwards with s
    rw [←row_cast ζ s,←row_cast ζ (s+y),←Kshear ζ yp.le];dsimp only [F];push_cast;ring
  have Q:(∫ y in Ioi (0:ℝ),∫ s in Ioi (0:ℝ),rowFun ζ s*rowFun ζ (s+y)*triangular ζ s y)=
      Complex.ofReal (∫ y in Ioi (0:ℝ),∫ s in Ioi (0:ℝ),F (s,s+y)):=by
    rw [←integral_complex_ofReal (μ:=volume.restrict (Ioi (0:ℝ)))];exact integral_congr_ae (good.mono (fun y hy=>sec y hy))
  rw [←triangular_inner_integral,Q];norm_num [Complex.mul_re];exact H

theorem kernel_eq {ζ:ℂ} {s t:ℝ} (sp:0<s) (tp:0<t):forwardKernel (W6 ζ) s t=realKernel ζ (s,t):=by
  have up {u v:ℝ} (up:0<u) (uv:u≤v):forwardKernel (W6 ζ) u v=realKernel ζ (u,v):=by
    have H:=(W6_kernel ζ (s:=u) (y:=v-u) up (sub_nonneg.mpr uv)).trans (Kshear ζ (s:=u) (y:=v-u) (sub_nonneg.mpr uv)).symm
    rw [show u+(v-u)=v by ring] at H;exact Complex.ofReal_injective H
  rcases le_total s t with h|h
  · exact up sp h
  · rw [forwardKernel_symm (W6 ζ) s t,realKernel_symm ζ s t];exact up tp h

theorem finite_schur_action {p:ℝ×ℝ} (hp:p∈closedBall ShotIntegerCertificate.centerP (1/10^10:ℝ))
    (g:ℝ→ℝ) (gm:Measurable g) (gi:MemLp g 2 ritzHalfMeasure):
    let ζ:=shotArg p
    let W:=W6 ζ
    let μ:=ritzHalfMeasure
    let E:=∫ s,g s^2 ∂μ
    let c:=forwardScalar W
    let b:=∫ s,forwardRow W s*g s ∂μ
    0.65≤c ∧ |forwardSchur W g|≤0.8*E ∧ (b/c)^2≤3*E:=by
  intro ζ W μ E c b
  let ν:=μ.prod μ
  have good:∀ᵐ s ∂μ,0<s:=ae_restrict_mem measurableSet_Ioi
  obtain ⟨rm,km,Rs,Ks⟩:=finite_real_norms ζ
  obtain ⟨cl,cu,bl,bu,ku,hl,fee⟩:=finite_prices hp
  have ct:c=(c6 ζ).re:=W6_scalar ζ
  have cp:0<c:=by rw [ct];linarith
  have BB:b=∫ s,realRow ζ s*g s ∂μ:=by
    apply integral_congr_ae;filter_upwards [good] with s h
    rw [show forwardRow W s=realRow ζ s from Complex.ofReal_injective ((W6_row ζ h).trans (row_cast ζ s).symm)]
  have KK:(∫ q,forwardKernel W q.1 q.2*g q.1*g q.2 ∂ν)=(∫ q,realKernel ζ q*g q.1*g q.2 ∂ν):=by
    apply integral_congr_ae;filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=μ)).ae good,(Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=μ)).ae good] with q qs qt
    rw [kernel_eq qs qt]
  have F:=(signed_HS (realKernel ζ) (realRow ζ) g cp (realRow_meas ζ) gm km rm gi)
  have pay: |forwardSchur W g|≤0.8*E:=by
    change |(∫ q,forwardKernel W q.1 q.2*g q.1*g q.2 ∂ν)-b^2/c|≤_
    rw [KK,BB];apply F;rw [Ks,Rs,finite_inner,ct];exact fee
  have bi:=memLp_one_iff_integrable.mp (rm.fun_mul (r:=1) gi)
  have S:=shell_time_cauchy μ (fun s=>realRow ζ s*g s) (fun s=>|realRow ζ s|) (fun s=>|g s|) 1 zero_le_one bi rm.norm gi.norm
    (Eventually.of_forall fun _=>abs_nonneg _) (Eventually.of_forall fun _=>abs_nonneg _) (Eventually.of_forall fun _=>by simp [abs_mul])
  simp only [one_mul,sq_abs,←BB] at S
  have E0:0≤E:=integral_nonneg (fun _=>sq_nonneg _)
  have R0:0≤∫ x,realRow ζ x^2 ∂μ:=integral_nonneg (fun _=>sq_nonneg _)
  have N:=pow_le_pow_left₀ (abs_nonneg _) S 2
  change |b|^2≤(Real.sqrt (∫ x,realRow ζ x^2 ∂μ)*Real.sqrt E)^2 at N
  rw [sq_abs,mul_pow,Real.sq_sqrt R0,Real.sq_sqrt E0,Rs] at N
  have scalar:c^2*3≥(row6 ζ).re:=by rw [ct];nlinarith only [bu,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.65) cl 2]
  refine ⟨ct ▸ cl,pay,?_⟩
  rw [div_pow];apply (div_le_iff₀ (sq_pos_of_pos cp)).mpr
  linarith only [N,mul_le_mul_of_nonneg_right scalar E0]
end KS.Stability.ForwardPhase