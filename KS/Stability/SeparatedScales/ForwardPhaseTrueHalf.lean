import KS.Stability.SeparatedScales.ForwardPhaseFiniteSchur
import KS.Stability.SeparatedScales.ForwardPhaseAffineTail
import KS.Stability.SeparatedScales.ForwardPhaseWeightData
open Set MeasureTheory Metric
namespace KS.Stability.ForwardPhase

theorem true_half_rank {p:ℝ×ℝ} (hp:p∈closedBall ShotIntegerCertificate.centerP (1/10^10:ℝ))
    (V f:ℝ→ℝ) (vm:Measurable V) (fm:Measurable f)
    (tail:∀ x>0,|V x-W6 (shotArg p) x|≤0.005*Real.exp (-(7/2)*x))
    (hf:∀ x≥0,AbsolutelyContinuousOnInterval f 0 x) (hd:∀ x≥0,AbsolutelyContinuousOnInterval (deriv f) 0 x)
    (gi:IntegrableOn (fun s=>(deriv (deriv f) s)^2) (Ioi 0))
    (iw:IntegrableOn (fun x=>|W6 (shotArg p) x| *(1+x)^3) (Ioi 0))
    (ip:IntegrableOn (fun x=>W6 (shotArg p) x*(f x-f 0)^2) (Ioi 0)):
    let μ:=ritzHalfMeasure
    let E:=∫ s,(deriv (deriv f) s)^2 ∂μ
    0.19*E≤E+∫ x,V x*(f x-f 0)^2 ∂μ:=by
  intro μ E
  let W:=W6 (shotArg p)
  let g:=deriv (deriv f)
  let s:=(∫ x,forwardRow W x*g x ∂μ)/forwardScalar W
  have wm:Measurable W:=W6_meas _
  have gp:MemLp g 2 μ:=(memLp_two_iff_integrable_sq (measurable_deriv _).aestronglyMeasurable).mpr gi
  obtain ⟨cl,sc,sp⟩:=finite_schur_action hp g (measurable_deriv _) gp
  have act:=origin_half_form W f wm iw hf hd gi (lt_of_lt_of_le (by norm_num) cl)
  have ep:0≤E:=integral_nonneg (fun _=>sq_nonneg _)
  obtain ⟨itr,terr⟩:=affine_tail (fun x=>V x-W x) f (vm.sub wm) fm tail hf hd gi
  have add:(∫ x,V x*(f x-f 0)^2 ∂μ)=(∫ x,(V x-W x)*(f x-f 0)^2 ∂μ)+(∫ x,W x*(f x-f 0)^2 ∂μ):=by
    rw [←integral_add itr ip];apply integral_congr_ae;filter_upwards with x;ring
  apply affine_refund (a:=deriv f 0) (s:=s) (c:=forwardScalar W) (W:=E+∫ x,W x*(f x-f 0)^2 ∂μ) ep cl sp
  · rw [act]
    dsimp only [s];linarith [(abs_le.mp sc).1]
  · rw [add];linarith [(abs_le.mp terr).1]
end KS.Stability.ForwardPhase
