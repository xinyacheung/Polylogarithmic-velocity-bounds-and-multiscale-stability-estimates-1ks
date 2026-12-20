import KS.Stability.SeparatedScales.ReceiverSecondJet
import KS.Stability.SeparatedScales.ReceiverSelectedIntegral
import KS.Stability.Flanks.AmplitudeGate
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- On every actual compact schedule window, the measured second jet along a
measurably selected bounded phase has an integrable (also gated) squared charge.
No time differentiability of the phase is required. -/
theorem separated_scale_receiver_selected_curvature {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ}
    {a b c d L H rad a₀:ℝ} (ap:0<a) (ab:a≤b) (cd:c≤d) (lh:L≤H)
    (η Φ:ℝ→ℝ) (cη:ContDiff ℝ 2 η) (cΦ:ContDiff ℝ 2 Φ)
    (z m A ξ:ℝ→ℝ) (zc:ContinuousOn z (Icc a b)) (mc:ContinuousOn m (Icc a b))
    (Ac:ContinuousOn A (Icc a b)) (pm:Measurable ξ) (bounds:∀ t∈Icc a b,ξ t∈Icc L H):
    let U:=physicalKSHeightSlope φ hφ
    let ψ:=fun t x=>η ((x-z t)/rad)
    let k:=fun t=>(A t)^(1/3:ℝ)
    let S:=fun t x=>m t+A t*Φ (k t*(x-ξ t))
    let J:=fun t=>∫ x in c..d,(iteratedDeriv 2 ((ψ t)*(U t-S t)) x)^2
    IntervalIntegrable J volume a b ∧ IntervalIntegrable (fun t=>macroFlankAmplitudeGate a₀ (A t)*J t) volume a b := by
  intro U ψ k S J
  let K:=(Icc a b ×ˢ Icc L H) ×ˢ Icc c d
  let T:=fun w:(ℝ×ℝ)×ℝ=>w.1.1
  let P:=fun w:(ℝ×ℝ)×ℝ=>w.1.2
  let X:=fun w:(ℝ×ℝ)×ℝ=>w.2
  let Y:=fun w:(ℝ×ℝ)×ℝ=>(X w-z (T w))/rad
  let B:=fun w:(ℝ×ℝ)×ℝ=>k (T w)*(X w-P w)
  let Uf:=fun (i:ℕ) (w:(ℝ×ℝ)×ℝ)=>iteratedDeriv i (U (T w)) (X w)
  let f:=fun w=>
    rad⁻¹^2*deriv (deriv η) (Y w)*(Uf 0 w-(m (T w)+A (T w)*Φ (B w)))+
    2*rad⁻¹*deriv η (Y w)*(Uf 1 w-A (T w)*k (T w)*deriv Φ (B w))+
    η (Y w)*(Uf 2 w-A (T w)*(k (T w))^2*deriv (deriv Φ) (B w))
  have ct:Continuous T:=continuous_fst.fst
  have cx:Continuous X:=continuous_snd
  have cq:Continuous P:=continuous_fst.snd
  have mt:MapsTo T K (Icc a b):=fun _ h=>h.1.1
  have Z:=zc.comp ct.continuousOn mt
  have Mc:=mc.comp ct.continuousOn mt
  have Ac':=Ac.comp ct.continuousOn mt
  have kc:ContinuousOn k (Icc a b):=(Real.continuous_rpow_const (by norm_num : (0:ℝ)≤1/3)).comp_continuousOn Ac
  have kC:=kc.comp ct.continuousOn mt
  have cy:ContinuousOn Y K:=(cx.continuousOn.sub Z).div_const _
  have cb:ContinuousOn B K:=kC.mul (cx.sub cq).continuousOn
  have field (i:ℕ) (lim:i≤2):ContinuousOn (Uf i) K:=by
    have Ci:=physicalKS_slope_joint_jet φ hφ i (by omega)
    have map:MapsTo (fun w=>(T w,X w)) K (Ioi (0:ℝ) ×ˢ (univ:Set ℝ)):=fun w hw=>⟨ap.trans_le (mt hw).1,mem_univ _⟩
    exact Ci.comp ((ct.prodMk cx).continuousOn) map
  have dη:Continuous (deriv η):=cη.continuous_deriv (by decide)
  have ddη:Continuous (deriv (deriv η)):=(show ContDiff ℝ 1 (deriv η) from cη.deriv').continuous_deriv (by decide)
  have dΦ:Continuous (deriv Φ):=cΦ.continuous_deriv (by decide)
  have ddΦ:Continuous (deriv (deriv Φ)):=(show ContDiff ℝ 1 (deriv Φ) from cΦ.deriv').continuous_deriv (by decide)
  have C:ContinuousOn f K:=by
    exact (((continuousOn_const.mul (ddη.comp_continuousOn cy)).mul
      ((field 0 (by decide)).sub (Mc.add (Ac'.mul (cΦ.continuous.comp_continuousOn cb))))).add
      ((continuousOn_const.mul (dη.comp_continuousOn cy)).mul ((field 1 (by decide)).sub
        ((Ac'.mul kC).mul (dΦ.comp_continuousOn cb))))).add
      ((cη.continuous.comp_continuousOn cy).mul ((field 2 (by decide)).sub
        ((Ac'.mul (kC.pow 2)).mul (ddΦ.comp_continuousOn cb))))
  have I:=separated_scale_receiver_selected_integral ab cd lh f ξ pm bounds C
  have JI:IntervalIntegrable J volume a b:=by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ab).mpr
    apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le ab).mp I).congr_fun _ measurableSet_Ioc
    intro t ht
    have tp:=ap.trans ht.1
    have uC:ContDiff ℝ 2 (U t):=(physicalKSHeightSlope_space_contDiff_four φ hφ tp).of_le (by norm_num)
    apply intervalIntegral.integral_congr
    intro x _
    have jet:=separated_scale_receiver_second_jet uC cη cΦ rad (z t) (m t) (A t) (k t) (ξ t) x
    dsimp only [f,Uf,T,X,P,Y,B]
    have id : (ψ t)*(U t-S t)=fun x=>η ((x-z t)/rad)*(U t x-(m t+A t*Φ (k t*(x-ξ t)))):=rfl
    simp only [id,iteratedDeriv_succ,iteratedDeriv_zero]
    exact congrArg (fun q:ℝ=>q^2) jet.symm
  refine ⟨JI,JI.continuousOn_mul ?_⟩
  rw [uIcc_of_le ab]
  have cg:Continuous (macroFlankAmplitudeGate a₀):=by unfold macroFlankAmplitudeGate;fun_prop
  exact cg.comp_continuousOn Ac

end KS.Stability

