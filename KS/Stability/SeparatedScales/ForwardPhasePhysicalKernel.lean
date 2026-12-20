import KS.Stability.SeparatedScales.ForwardPhasePhysicalRows
import KS.Stability.SeparatedScales.ForwardPhaseKernelNorm
open Complex Set MeasureTheory
namespace KS.Stability.ForwardPhase

noncomputable def W6 (ζ:ℂ) (x:ℝ):ℝ:=(sixV ζ x).re
theorem W6_scalar (ζ:ℂ):forwardScalar (W6 ζ)=(c6 ζ).re:=by
  obtain ⟨I,Q⟩:=scalar_integral ζ
  have R:=integral_re (𝕜:=ℂ) I
  change (∫ x in Ioi (0:ℝ),(sixV ζ x*(x:ℂ)^2).re)=(∫ x in Ioi (0:ℝ),sixV ζ x*(x:ℂ)^2).re at R
  have E:=R.trans (congrArg Complex.re Q)
  simpa only [forwardScalar,W6,ritzHalfMeasure,←Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] using E

theorem W6_row (ζ:ℂ) {s:ℝ} (sp:0<s):Complex.ofReal (forwardRow (W6 ζ) s)=rowFun ζ s:=by
  have J:(∫ x,W6 ζ x*x*ritzRamp x s ∂ritzHalfMeasure)=∫ x in Ioi s,W6 ζ x*x*(x-s):=by
    simpa [integral_Ici_eq_integral_Ioi] using (shock_ritz_free_trace_coefficients (W6 ζ) (fun _=>0) true sp).1
  rw [(slope_tails ζ s 0).1];apply congrArg Complex.ofReal
  dsimp only [forwardRow];rw [J]
  have E (x:ℝ):W6 ζ x*x*(x-s)=W6 ζ x*(x-s)^2+s*(W6 ζ x*(x-s)^1):=by ring
  simp_rw [E];unfold W6;rw [integral_add (six_tail_moment ζ s 2).1 ((six_tail_moment ζ s 1).1.const_mul s),integral_const_mul];rfl

theorem W6_kernel (ζ:ℂ) {s y:ℝ} (sp:0<s) (yp:0≤y):
    Complex.ofReal (forwardKernel (W6 ζ) s (s+y))=triangular ζ s y:=by
  let t:=s+y
  have J2:IntegrableOn (fun x=>W6 ζ x*(x-t)^2) (Ici t) volume:=(integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr (six_tail_moment ζ t 2).1
  have J1:IntegrableOn (fun x=>W6 ζ x*(x-t)) (Ici t) volume:=by
    apply (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr;simpa only [pow_one,W6] using (six_tail_moment ζ t 1).1
  have J:=shock_ritz_triangle_kernel (W6 ζ) (fun _=>0) sp (show s≤t by dsimp [t];linarith) J2 J1
  rw [(slope_tails ζ s y).2];apply congrArg Complex.ofReal
  simpa [sixTail,W6,forwardKernel,t,integral_Ici_eq_integral_Ioi] using J

theorem forwardKernel_symm (V:ℝ→ℝ) (s t:ℝ):forwardKernel V s t=forwardKernel V t s:=by
  unfold forwardKernel;apply integral_congr_ae;filter_upwards with x;ring

theorem W6_row_sq (ζ:ℂ):
    IntegrableOn (fun x=>(forwardRow (W6 ζ) x)^2) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ),(forwardRow (W6 ζ) x)^2)=(row6 ζ).re :=by
  obtain ⟨I,Q⟩:=row_sqr_integral ζ
  have E: (fun x=>((rowFun ζ x)^2).re)=ᵐ[volume.restrict (Ioi 0)] fun x=>(forwardRow (W6 ζ) x)^2:=by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with x hx
    rw [←W6_row ζ hx,←Complex.ofReal_pow,Complex.ofReal_re]
  have J:IntegrableOn (fun x=>((rowFun ζ x)^2).re) (Ioi 0) volume:=I.re
  have R:=integral_re (𝕜:=ℂ) I
  change (∫ x in Ioi (0:ℝ),((rowFun ζ x)^2).re)=(∫ x in Ioi (0:ℝ),rowFun ζ x^2).re at R
  exact ⟨J.congr E,(integral_congr_ae E).symm.trans (R.trans (congrArg Complex.re Q))⟩
end KS.Stability.ForwardPhase