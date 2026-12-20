import KS.Stability.SeparatedScales.ForwardPhaseShortLowCosts
import KS.Stability.DeepWings.ActualParameterFlux
import KS.Stability.DeepWings.ActualTemplateAmplitudeLip
import KS.Stability.Flanks.TransportWindow
open Set MeasureTheory Metric Filter
namespace KS.Stability.ForwardPhase
open RitzModeLedger

noncomputable def amplitudeBasis (Φ:ℝ→ℝ) (k ξ x:ℝ):ℝ:=
  Φ (k*(x-ξ))+(k*(x-ξ))*deriv Φ (k*(x-ξ))/3

noncomputable def rawShapeFee (ψ U S:ℝ→ℝ) (m ξ k dm da speed rank l r:ℝ) (Φ:ℝ→ℝ):ℝ:=
  let R:=fun x=>U x-S x
  let Y:=ψ*R
  let χ:=ψ*ψ
  let cut:=fun x=>6*(deriv ψ x)^2*(deriv R x)^2-
    ((deriv ψ x)^2+4*deriv ψ x*iteratedDeriv 3 ψ x+3*(iteratedDeriv 2 ψ x)^2)*(R x)^2
  let shell:=fun x=>deriv χ x*(R x)^2*((S x-speed)/2+R x/3)-χ x*R x*(dm+da*amplitudeBasis Φ k ξ x)+
    χ x*R x*(-iteratedDeriv 4 S x-iteratedDeriv 2 S x-(S x-m)*deriv S x)
  rank+∫ x in l..r,(deriv Y x)^2+cut x+shell x

theorem raw_gate_fee {φ:H1} {hφ} {Φ:ℝ→ℝ} {Ct:ℝ} (F:FrozenReference Φ Ct)
    {t k ξ m dm da speed rank l r gate δ low tr:ℝ} (tp:0<t) (lr:l≤r) (g0:0≤gate) (g1:gate≤1)
    (rl:0≤rank+low) (tr0:0≤tr) (ψ:ℝ→ℝ) (sc:ContDiff ℝ 4 ψ):
    let U:=physicalKSHeightSlope φ hφ t
    let S:=fun x=>m+k^3*Φ (k*(x-ξ))
    let R:=fun x=>U x-S x
    let Y:=ψ*R
    let χ:=ψ*ψ
    let cut:=fun x=>6*(deriv ψ x)^2*(deriv R x)^2-
      ((deriv ψ x)^2+4*deriv ψ x*iteratedDeriv 3 ψ x+3*(iteratedDeriv 2 ψ x)^2)*(R x)^2
    let D:=fun x=> -iteratedDeriv 4 S x-iteratedDeriv 2 S x-(S x-m)*deriv S x
    let cur:=∫ x in l..r,(iteratedDeriv 2 Y x)^2
    let X:=gate*(∫ x in l..r,(ψ x)^2*|R x|)
    (∫ x in l..r,(deriv Y x)^2+cut x+χ x*R x*D x)≤δ*cur+low →
    (∫ x in l..r,deriv χ x*(R x)^2*((S x-speed)/2+R x/3))≤tr →
    gate*rawShapeFee ψ U S m ξ k dm da speed rank l r Φ≤
      rank+low+tr+(|dm|+102*|da|)*X+gate*δ*cur:=by
  intro U S R Y χ cut D cur X L T
  have Sr:ContDiff ℝ 4 S:=contDiff_const.add (contDiff_const.mul ((F.regular.of_le (by decide)).comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))
  have Rr:ContDiff ℝ 4 R:=(physicalKSHeightSlope_space_contDiff_four φ hφ tp).sub Sr
  have Yr:ContDiff ℝ 4 Y:=sc.mul Rr
  have χr:ContDiff ℝ 4 χ:=sc.mul sc
  let P:=fun x=> -(ψ x)^2*R x*(dm+da*amplitudeBasis Φ k ξ x)
  let H:=fun x=>(deriv Y x)^2+cut x+χ x*R x*D x
  let W:=fun x=>deriv χ x*(R x)^2*((S x-speed)/2+R x/3)
  have yc:=Yr.continuous_deriv (by decide)
  have dc:Continuous D:=by
    have d4:=Sr.continuous_iteratedDeriv 4 (by decide);have d2:=Sr.continuous_iteratedDeriv 2 (by decide);have sd:=Sr.continuous_deriv (by decide)
    have cs:=Sr.continuous;dsimp only [D];fun_prop
  have rc:=Rr.continuous
  have cc:Continuous cut:=by
    have d1:=sc.continuous_deriv (by decide);have d2:=sc.continuous_iteratedDeriv 2 (by decide);have d3:=sc.continuous_iteratedDeriv 3 (by decide);have r1:=Rr.continuous_deriv (by decide)
    dsimp only [cut];fun_prop
  have hc:Continuous H:=((yc.pow 2).add cc).add ((χr.continuous.mul rc).mul dc)
  have wc:Continuous W:=((χr.continuous_deriv (by decide)).mul (rc.pow 2)).mul (((Sr.continuous.sub continuous_const).div_const 2).add (rc.div_const 3))
  have bC:Continuous (amplitudeBasis Φ k ξ):=by
    have cc:=F.regular.continuous;have cd:=F.regular.continuous_deriv (by decide);unfold amplitudeBasis;fun_prop
  have pc:Continuous P:=(((sc.continuous.pow 2).neg.mul rc).mul (continuous_const.add (continuous_const.mul bC)))
  have bd (x:ℝ) (_:x∈Icc l r):|amplitudeBasis Φ k ξ x|≤102:=by
    have A:=actual_deep_wing_amplitude_coefficient_of_tail Φ (by norm_num : (0:ℝ)<1/3) (by norm_num : (0:ℝ)≤100) F.amplitude
      (fun y=>by simpa only [iteratedDeriv_one] using F.jets y 1 (by decide) (by decide)) (k*(x-ξ))
    dsimp only [amplitudeBasis];linarith
  have param:(∫ x in l..r,P x)≤(|dm|+102*|da|)*(∫ x in l..r,(ψ x)^2*|R x|):=
    actual_deep_wing_parameter_flux φ hφ tp lr ψ S (amplitudeBasis Φ k ξ) sc.continuous Sr.continuous bC bd
  have HI:IntervalIntegrable (fun x=>H x+W x) volume l r:=(hc.add wc).intervalIntegrable ..
  have eq:rawShapeFee ψ U S m ξ k dm da speed rank l r Φ=
      rank+(∫ x in l..r,H x)+(∫ x in l..r,W x)+(∫ x in l..r,P x):=by
    change rank+(∫ x in l..r,deriv Y x^2+cut x+(deriv χ x*R x^2*((S x-speed)/2+R x/3)-χ x*R x*(dm+da*amplitudeBasis Φ k ξ x)+χ x*R x*D x))=_
    rw [show (∫ x in l..r,deriv Y x^2+cut x+(deriv χ x*R x^2*((S x-speed)/2+R x/3)-χ x*R x*(dm+da*amplitudeBasis Φ k ξ x)+χ x*R x*D x))=∫ x in l..r,H x+W x+P x from
      intervalIntegral.integral_congr (fun x _=>by dsimp only [H,W,P,χ,Pi.mul_apply];ring)]
    rw [intervalIntegral.integral_add HI (pc.intervalIntegrable l r),intervalIntegral.integral_add (hc.intervalIntegrable l r) (wc.intervalIntegrable l r)];ring
  change (∫ x in l..r,H x)≤δ*cur+low at L
  change (∫ x in l..r,W x)≤tr at T
  rw [eq];dsimp only [X]
  nlinarith only [mul_le_mul_of_nonneg_left L g0,mul_le_mul_of_nonneg_left T g0,mul_le_mul_of_nonneg_left param g0,
    mul_le_of_le_one_left rl g1,mul_le_of_le_one_left tr0 g1]
end KS.Stability.ForwardPhase
