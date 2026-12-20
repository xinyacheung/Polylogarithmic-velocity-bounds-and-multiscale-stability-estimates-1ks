import KS.Stability.SeparatedScales.ForwardPhasePhysicalKernel
import KS.Stability.SeparatedScales.ForwardPhaseKernelInner
import KS.Stability.SeparatedScales.ForwardPhaseTriangleMeasure
open Complex Set MeasureTheory Filter
namespace KS.Stability.ForwardPhase

noncomputable def realRow (ζ:ℂ) (s:ℝ):ℝ:=(rowFun ζ s).re
noncomputable def realKernel (ζ:ℂ) (p:ℝ×ℝ):ℝ:=if p.1≤p.2 then (triangular ζ p.1 (p.2-p.1)).re else (triangular ζ p.2 (p.1-p.2)).re

private theorem cont_total {Ω:Type} [TopologicalSpace Ω] (l:List Mode) (f:Mode→Ω→ℂ) (H:∀ i∈l,Continuous (f i)):
    Continuous (fun x=>total l (fun i=>f i x)):=by
  induction l with
  | nil=>exact continuous_const
  | cons i l ih=>exact (H i (by simp)).add (ih (fun u hu=>H u (List.mem_cons_of_mem _ hu)))

theorem realRow_meas (ζ:ℂ):Measurable (realRow ζ):=by
  apply Complex.continuous_re.measurable.comp
  apply Continuous.measurable
  exact cont_total modes (fun i x=>rowMode ζ i x) (fun i _=>by unfold rowMode ex;fun_prop)
theorem realKernel_meas (ζ:ℂ):Measurable (realKernel ζ):=by
  have C:Continuous (fun p:ℝ×ℝ=>triangular ζ p.1 p.2):=by
    apply cont_total;intro i hi;dsimp only [rowMode,ex];fun_prop
  have h (f:ℝ×ℝ→ℝ×ℝ) (fc:Continuous f):Measurable (fun p=>(triangular ζ (f p).1 (f p).2).re):=Complex.continuous_re.measurable.comp (C.comp fc).measurable
  apply Measurable.ite (measurableSet_le measurable_fst measurable_snd)
  · exact h (fun p=>(p.1,p.2-p.1)) (by fun_prop)
  · exact h (fun p=>(p.2,p.1-p.2)) (by fun_prop)

theorem realKernel_symm (ζ:ℂ) (s t:ℝ):realKernel ζ (s,t)=realKernel ζ (t,s):=by
  rcases lt_trichotomy s t with h|rfl|h <;> first | rfl | simp [realKernel,h.le,not_le.mpr h]
theorem Kshear (ζ:ℂ) {s y:ℝ} (yp:0≤y):Complex.ofReal (realKernel ζ (s,s+y))=triangular ζ s y:=by
  rw [realKernel];simp only [show s≤s+y by linarith,ite_true,add_sub_cancel_left]
  rw [(slope_tails ζ s y).2,Complex.ofReal_re]
theorem row_cast (ζ:ℂ) (s:ℝ):Complex.ofReal (realRow ζ s)=rowFun ζ s:=by
  rw [realRow,(slope_tails ζ s 0).1,Complex.ofReal_re]

private theorem integrable_total {Ω:Type} [MeasurableSpace Ω] (μ:Measure Ω) (l:List Mode) (f:Mode→Ω→ℂ)
    (H:∀ i∈l,Integrable (f i) μ):Integrable (fun x=>total l (fun i=>f i x)) μ:=by
  induction l with
  | nil=>exact integrable_zero _ _ _
  | cons i l ih=>exact (H i (by simp)).add (ih (fun u hu=>H u (List.mem_cons_of_mem _ hu)))

private theorem shear_square_integrable (ζ:ℂ):
    Integrable (fun p:ℝ×ℝ=>triangular ζ p.1 p.2^2) (ritzHalfMeasure.prod ritzHalfMeasure):=by
  let μ:=ritzHalfMeasure
  let F:=fun (i j:Mode) (p:ℝ×ℝ)=>ex (plusIdx i j) p.1*(rowMode ζ i p.2*rowMode ζ j p.2)
  have I (i:Mode) (hi:i∈modes) (j:Mode) (hj:j∈modes):Integrable (F i j) (μ.prod μ):=by
    have X:= (raw_moment (plus_valid (mode_valid hi) (mode_valid hj)) 0).1
    simp only [pow_zero,one_mul] at X
    exact X.mul_prod (pair_integral ζ (mode_valid hi) (mode_valid hj)).1
  apply (integrable_total _ modes _ (fun i hi=>integrable_total _ modes _ (fun j hj=>I i hi j hj))).congr
  filter_upwards with p;rw [pow_two,triangular,total_mul];apply total_congr_on;intro i hi
  rw [mul_total];apply total_congr_on;intro j hj
  dsimp only [F];rw [←ex_product (mode_valid hi) (mode_valid hj)];ring

theorem finite_real_norms (ζ:ℂ):
    let μ:=ritzHalfMeasure
    let ν:=μ.prod μ
    MemLp (realRow ζ) 2 μ ∧ MemLp (realKernel ζ) 2 ν ∧
    (∫ s,realRow ζ s^2 ∂μ)=(row6 ζ).re ∧ (∫ p,realKernel ζ p^2 ∂ν)=(kernel6 ζ).re :=by
  intro μ ν
  obtain ⟨RI,RE⟩:=row_sqr_integral ζ
  have r (s:ℝ):(rowFun ζ s^2).re=realRow ζ s^2:=by rw [←row_cast ζ s,←Complex.ofReal_pow,Complex.ofReal_re]
  have ri:Integrable (fun s=>(realRow ζ s)^2) μ:=by have J:Integrable (fun s=>(rowFun ζ s^2).re) μ:=RI.re;simpa only [r] using J
  have RB:=integral_re (𝕜:=ℂ) RI
  change (∫ s,(rowFun ζ s^2).re ∂μ)=(∫ s,rowFun ζ s^2 ∂μ).re at RB
  simp only [r] at RB
  have RR:=RB.trans (congrArg Complex.re RE)
  have X:Integrable (fun p:ℝ×ℝ=>(triangular ζ p.1 p.2^2).re) ν:=(shear_square_integrable ζ).re
  have good:∀ᵐ s ∂μ,0<s:=ae_restrict_mem measurableSet_Ioi
  have Ig:Integrable (fun p:ℝ×ℝ=>realKernel ζ (shear p)^2) ν:=by
    apply X.congr;filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=μ)).ae good] with p hp
    change (triangular ζ p.1 p.2^2).re=realKernel ζ (p.1,p.1+p.2)^2
    rw [←Kshear ζ hp.le,←Complex.ofReal_pow,Complex.ofReal_re]
  have sym (s t:ℝ):realKernel ζ (s,t)^2=realKernel ζ (t,s)^2:=by rw [realKernel_symm ζ s t]
  have KI:=symmetric_integrable_of_shear (fun p=>realKernel ζ p^2) sym Ig
  refine ⟨(memLp_two_iff_integrable_sq (realRow_meas ζ).aestronglyMeasurable).mpr ri,
    (memLp_two_iff_integrable_sq (realKernel_meas ζ).aestronglyMeasurable).mpr KI,RR,?_⟩
  have F:=(symmetric_half_integral (fun p=>realKernel ζ p^2) sym KI).1
  rw [F,←triangular_sqr_integral]
  have I (s:ℝ): (∫ y in Ioi (0:ℝ),triangular ζ s y^2)=Complex.ofReal (∫ y in Ioi (0:ℝ),realKernel ζ (s,s+y)^2):=by
    rw [←integral_complex_ofReal (μ:=volume.restrict (Ioi (0:ℝ)))];apply integral_congr_ae;filter_upwards [good] with y hy
    rw [←Kshear ζ hy.le,Complex.ofReal_pow]
  simp_rw [I];rw [integral_complex_ofReal (μ:=volume.restrict (Ioi (0:ℝ)))];norm_num [Complex.mul_re]
end KS.Stability.ForwardPhase