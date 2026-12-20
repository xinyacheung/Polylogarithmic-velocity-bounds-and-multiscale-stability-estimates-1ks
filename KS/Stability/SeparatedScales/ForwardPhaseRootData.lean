import KS.Stability.SeparatedScales.ForwardPhaseRootTail
import KS.Stability.Ritz.ModeLedgerFixedProfile
import KS.Stability.Reverse.JointSmoothShockProfile
import KS.Stability.Reverse.JointTrueShockPhaseBudget
import KS.Stability.Ritz.DecayingMoments
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
open Complex Set Metric MeasureTheory MeasureTheory.Measure Filter
open scoped Topology
namespace KS.Stability.ForwardPhase
open ShotIntegerCertificate

private theorem from_half_even (F:ℝ→ℝ) (even:∀ x,F (-x)=F x) (hi:IntegrableOn F (Ioi 0)):Integrable F:=by
  let G:ℝ→ℝ:=(Ioi (0:ℝ)).indicator F
  have I:Integrable G:=hi.integrable_indicator measurableSet_Ioi
  have J:Integrable (fun x=>G (-x)):=memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr I).comp_measurePreserving (Measure.measurePreserving_neg (volume:Measure ℝ)))
  apply (I.add J).congr
  filter_upwards [ae_ne (μ:=volume) (0:ℝ)] with x hx
  rcases lt_or_gt_of_ne hx with h|h
  · have a:x∉Ioi (0:ℝ):=not_lt.mpr h.le
    have b:-x∈Ioi (0:ℝ):=neg_pos.mpr h
    change G x+G (-x)=F x
    rw [show G x=0 from indicator_of_notMem a F,show G (-x)=F (-x) from indicator_of_mem b F,even,zero_add]
  · have a:x∈Ioi (0:ℝ):=h
    have b:-x∉Ioi (0:ℝ):=not_lt.mpr (neg_nonpos.mpr h.le)
    change G x+G (-x)=F x
    rw [show G x=F x from indicator_of_mem a F,show G (-x)=0 from indicator_of_notMem b F,add_zero]

theorem qualified_root_data {p:ℝ×ℝ} (hp:p∈closedBall centerP (1/10^10:ℝ))
    (p0:shotFull 0 z 0 p=1) (p2:shotFull 0 z 2 p=0):
    let Φ:=profile p
    ContDiff ℝ 2 Φ ∧ (∀ x,Φ (-x)= -Φ x) ∧ (∀ x,|Φ x|≤100 ∧ |deriv Φ x|≤100) ∧
    Integrable (deriv Φ) ∧ (∫ x,deriv Φ x)= -2 ∧
    (∀ j:ℕ,j≤2 → Integrable (fun x=>|x|^j*|deriv Φ x|)) ∧ Φ 0=0 ∧
    (∑' n,shockSpatialLayer 0 z (shotArg p) 2 n 0).re=0:=by
  have eq: (⟨(1:ℝ)/2,Real.sqrt (3*(1:ℝ)^2+4*(0:ℝ))/2⟩:ℂ)=z:=by norm_num [z]
  have Q:=qualified_profile (ε:=0) (r:=1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp
  dsimp only at Q
  rw [eq] at Q
  obtain ⟨h0,h2,wave,tail⟩:=Q p0 p2
  intro Φ
  let G:=fun (j:ℕ) (x:ℝ)=>(∑' n,shockSpatialLayer 0 z (shotArg p) j n x).re
  let V:=shockExtend 1 (G 1)
  let W:=shockExtend (-1) (G 2)
  let Y:=shockExtend 1 (G 3)
  let Z:=shockExtend (-1) (G 4)
  change ∀ x,Φ (-x)= -Φ x ∧ HasDerivAt Φ (V x) x ∧ HasDerivAt V (W x) x ∧ HasDerivAt W (Y x) x ∧ HasDerivAt Y (Z x) x ∧ Z x+0*W x+Φ x*V x=0 at wave
  change ∀ x,0≤x → |Φ x+1|≤6*Real.exp (-(1/3:ℝ)*x) ∧ |Φ (-x)-1|≤6*Real.exp (-(1/3:ℝ)*x) at tail
  have cf:ContDiff ℝ 2 Φ:=(reverse_joint_smooth_shock_profile 0 Φ V W Y Z (fun x=>(wave x).2) 2).1
  have disk:=(whole_arg ((Metric.closedBall_subset_closedBall (by norm_num [shotR]):closedBall centerP (1/10^10:ℝ)⊆closedBall centerP (shotR:ℝ)) hp)).2.le
  have ev (x:ℝ):deriv Φ (-x)=deriv Φ x:=by
    have H:(fun x=>Φ (-x))= -Φ:=funext (fun x=>(wave x).1)
    have J:=deriv_comp_neg (f:=Φ) (x:=x);rw [H,deriv.neg] at J;linarith
  have decay (x:ℝ) (hx:0≤x):|deriv Φ x|≤100*Real.exp (-(1/3:ℝ)*x):=by
    have H:=actual_shooting_jet_decay (ε:=0) (r:=1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ disk x hx
    rw [(wave x).2.1.deriv]
    simpa [V,G,z,shockExtend,not_lt.mpr hx] using H.2.1
  have mom:∀ j:ℕ,j≤2 → Integrable (fun x=>|x|^j*|deriv Φ x|):=by
    intro j hj
    have C:=(shock_ritz_decaying_moments (deriv Φ) (measurable_deriv _) (by norm_num) (fun x hx=>decay x hx.le)).1
    apply from_half_even _ (fun x=>by rw [abs_neg,ev])
    apply C.mono' (by fun_prop)
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with x hx
    change 0<x at hx
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤|x|^j*|deriv Φ x|),abs_of_pos hx,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    interval_cases j <;> nlinarith only [hx.le,sq_nonneg x,pow_nonneg hx.le 3]
  have di:Integrable (deriv Φ):=by
    have J:Integrable (fun x=>|deriv Φ x|) volume:=by simpa only [pow_zero,one_mul] using mom 0 (by decide)
    apply J.mono' (measurable_deriv Φ).aestronglyMeasurable
    exact Eventually.of_forall (fun _=>le_rfl)
  have ex:Tendsto (fun x:ℝ=>6*Real.exp (-(1/3:ℝ)*x)) atTop (𝓝 0):=by
    have H:=Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (by norm_num : -(1/3:ℝ)<0)).mpr tendsto_id)
    simpa using H.const_mul (6:ℝ)
  have top:Tendsto Φ atTop (𝓝 (-1)):=by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ ex
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    simpa [Real.norm_eq_abs] using (tail x hx).1
  have bot:Tendsto Φ atBot (𝓝 1):=by
    have H:=top.comp tendsto_neg_atBot_atTop
    simpa only [Function.comp_def,(fun x=>(wave x).1),neg_neg] using H.neg
  have mass:=integral_of_hasDerivAt_of_tendsto (fun x=>(cf.differentiable (by decide) x).hasDerivAt) di bot top
  have cap:=(reverse_joint_shock_phase_budget Φ cf.continuous h0 tail).1
  have dcap (x:ℝ) (hx:0≤x):|deriv Φ x|≤100:=(decay x hx).trans (mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hx)))
  refine ⟨cf,fun x=>(wave x).1,fun x=>⟨(cap x).trans (by norm_num),?_⟩,di,by norm_num at mass;exact mass,mom,h0,by simpa [shockExtend,z] using h2⟩
  rcases le_or_gt 0 x with hx|hx
  · exact dcap x hx
  · rw [←ev];exact dcap (-x) (by linarith)
theorem root_data :
    ∃ p∈closedBall centerP (1/10^10:ℝ),let Φ:=profile p
    ContDiff ℝ 2 Φ ∧ (∀ x,Φ (-x)= -Φ x) ∧ (∀ x,|Φ x|≤100 ∧ |deriv Φ x|≤100) ∧
    Integrable (deriv Φ) ∧ (∫ x,deriv Φ x)= -2 ∧
    (∀ j:ℕ,j≤2 → Integrable (fun x=>|x|^j*|deriv Φ x|)) ∧ Φ 0=0 ∧
    (∑' n,shockSpatialLayer 0 z (shotArg p) 2 n 0).re=0:=by
  obtain ⟨r,rl,ru,rt,p,hp,p0,p2⟩:=actual_shooting_root (ε:=0) (by norm_num) (by norm_num)
  rw [pure_rate rl rt] at p0 p2
  simp only [one_pow,mul_one,mul_zero,add_zero] at p0 p2
  exact ⟨p,hp,qualified_root_data hp p0 p2⟩
end KS.Stability.ForwardPhase
