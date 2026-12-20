import KS.Stability.SeparatedScales.ForwardPhasePureWaveCost
import KS.Stability.SeparatedScales.ForwardPhaseCutCost
import KS.Stability.Flanks.LowerOrderPower
import KS.Stability.Flanks.PhysicalCenterCaps
open Set MeasureTheory Filter
namespace KS.Stability.ForwardPhase
open RitzModeLedger

def PhysicalLowOrderCosts (Φ:ℝ→ℝ) (J δ B:ℝ):Prop:=
    ∀ {V k c d t frame mark ξ:ℝ},1≤V → 0<k → k^3≤V → 0<t →
    ∀ {φ:H1} {hφ},let h:=(V^(-(1/3:ℝ)))^4*V^(3/4:ℝ)
    let rad:=h*V*V^(1/12000:ℝ)
    ∀ rp:0<rad,let ψ:=macroFlankShapeCutoff rad mark
    let m:=physicalTwoFlankCenter φ hφ rad rp t mark
    let U:=physicalKSHeightSlope φ hφ t
    let S:=fun x=>m+k^3*Φ (k*(x-ξ))
    let R:=fun x=>U x-S x
    let Y:=fun x=>ψ x*R x
    let cut:=fun x=>6*(deriv ψ x)^2*(deriv R x)^2-
      ((deriv ψ x)^2+4*deriv ψ x*iteratedDeriv 3 ψ x+3*(iteratedDeriv 2 ψ x)^2)*(R x)^2
    let defect:=fun x=> -iteratedDeriv 4 S x-iteratedDeriv 2 S x-(S x-m)*deriv S x
    c≤mark-2*rad → mark+2*rad≤d →
    (∀ x,|x-mark|≤2*rad → |U x-frame|≤V) →
    (∀ x∈Icc c d,|x-mark|≤2*rad → |deriv U x|≤J*V^(4/3:ℝ)) →
    (∫ x in c..d,(deriv Y x)^2+cut x+ψ x^2*R x*defect x)≤
      δ*(∫ x in c..d,(iteratedDeriv 2 Y x)^2)+B*V^(3-2/24000:ℝ)

theorem low_order_at_root {Φ:ℝ→ℝ} {Ct:ℝ} (F:FrozenReference Φ Ct) {J δ:ℝ}
    (jp:0≤J) (dp:0<δ):∃ B:ℝ,0≤B ∧ PhysicalLowOrderCosts Φ J δ B:=by
  obtain ⟨B₁,B₃,M,p1,p3,mp,price⟩:=cutoff_cost
  let C₁:=6*B₁*(J+100)^2
  let C₂:=64*B₃
  let C₄:=(1/(4*δ))*(16*M)
  have c1:0≤C₁:=by dsimp only [C₁];positivity
  have c2:0≤C₂:=by dsimp only [C₂];positivity
  have c4:0≤C₄:=by dsimp only [C₄];positivity
  let B:=C₁+C₂+2400+C₄
  have bp:0≤B:=by dsimp only [B];positivity
  refine ⟨B,bp,?_⟩
  intro V k c d t frame mark ξ v1 kp ku tp φ hφ h rad rp ψ m U S R Y cut defect left right cap jet
  have vp:=zero_lt_one.trans_le v1
  have cd:c≤d:=by linarith
  obtain ⟨_,_,cent⟩:=macro_flank_physical_center_caps (φ:=φ) (hφ:=hφ) (lab:=mark) tp rp cap
  obtain ⟨_,_,shape⟩:=macro_flank_shape_cutoff
  obtain ⟨sc,_,range,_,off,_,_,_⟩:=shape (rad:=rad) (h:=rad/40) (V:=1) rp (by positivity) (by norm_num) (by linarith) mark
  have Ur:ContDiff ℝ 4 U:=physicalKSHeightSlope_space_contDiff_four φ hφ tp
  have Sr:ContDiff ℝ 4 S:=contDiff_const.add (contDiff_const.mul ((F.regular.of_le (by decide)).comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))
  have Rr:ContDiff ℝ 2 R:=(Ur.sub Sr).of_le (by decide)
  have Yr:ContDiff ℝ 2 Y:=(sc.of_le (by norm_num)).mul Rr
  have rcap (x:ℝ) (hx:|x-mark|≤2*rad):|R x|≤4*V:=by
    have H:=abs_sub (U x-m) (k^3*Φ (k*(x-ξ)))
    rw [abs_mul,abs_of_nonneg (pow_nonneg kp.le 3)] at H
    change |U x-(m+k^3*Φ (k*(x-ξ)))|≤_
    rw [←sub_sub]
    have cm:|U x-m|≤2*V:=cent x hx
    linarith only [H,cm,vp.le,mul_le_mul ku (F.amplitude (k*(x-ξ))) (abs_nonneg _) vp.le]
  have wcap (x:ℝ) (hx:x∈Icc c d):|ψ x^2*R x|≤4*V:=by
    by_cases h:|x-mark|≤2*rad
    · rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (range x).1 (range x).2)).trans (rcap x h)
    · rw [show ψ x=0 from off x (le_of_not_ge h)];simp;positivity
  have wave:=pure_wave_cost F (m:=m) (ξ:=ξ) kp vp.le ku cd (fun x=>ψ x^2) R (sc.continuous.pow 2) Rr.continuous wcap
  have k4:k^4≤V^(4/3:ℝ):=by
    have H:=Real.rpow_le_rpow (pow_nonneg kp.le 3) ku (by norm_num : (0:ℝ)≤4/3)
    rw [←Real.rpow_natCast k 3,←Real.rpow_mul kp.le] at H
    norm_num at H;exact H
  have rad1:1≤rad:=by
    have H:=(scheduled_rad_power v1).2.2
    change V^(1+2/24000:ℝ)≤rad^3 at H
    by_contra hn
    have K:=pow_lt_one₀ rp.le (lt_of_not_ge hn) (by decide : 3≠0)
    linarith only [K,H,Real.one_le_rpow v1 (by norm_num : (0:ℝ)≤1+2/24000)]
  have rD (x:ℝ) (hx:x∈Icc c d) (hc:|x-mark|≤2*rad):|deriv R x|≤(J+100)*V^(4/3:ℝ):=by
    rw [show deriv R x=deriv U x-deriv S x from (Ur.differentiable (by decide) x).hasDerivAt.sub (Sr.differentiable (by decide) x).hasDerivAt |>.deriv]
    have sD:=F.jets (k*(x-ξ)) 1 (by decide) (by decide)
    simp only [iteratedDeriv_one] at sD
    have le:Real.exp (-(1/3:ℝ)*|k*(x-ξ)|)≤1:=Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (abs_nonneg _))
    have A:|deriv Φ (k*(x-ξ))|≤100:=sD.trans (by linarith)
    have B:|deriv S x|≤V^(4/3:ℝ)*100:=by
      rw [show deriv S x=k^4*deriv Φ (k*(x-ξ)) from wave.1 x,abs_mul,abs_of_nonneg (pow_nonneg kp.le 4)]
      exact mul_le_mul k4 A (abs_nonneg _) (Real.rpow_nonneg vp.le _)
    apply (abs_sub _ _).trans
    nlinarith only [jet x hx hc,B]
  have Kp:0≤(J+100)*V^(4/3:ℝ):=by positivity
  obtain ⟨cutB,massB⟩:=price (z:=mark) rp cd vp.le Kp R Rr (fun x hx hc=>⟨rcap x hc,rD x hx hc⟩)
  have Y1:ContDiff ℝ 1 (deriv Y):=Yr.deriv'
  have I2:IntervalIntegrable (fun x=>(deriv (deriv Y) x)^2) volume c d:=((Y1.continuous_deriv (by decide)).pow 2).intervalIntegrable ..
  have zc:ψ c=0:=off c (by rw [abs_sub_comm];exact (show 2*rad≤mark-c by linarith).trans (le_abs_self _))
  have zd:ψ d=0:=off d ((show 2*rad≤d-mark by linarith).trans (le_abs_self _))
  have pay:=reverse_joint_viscous_derivative_payment (fun _=>0) Y cd (show (0:ℝ)≤1 by norm_num) (show 0<2*δ by positivity) continuous_const (Yr.of_le (by decide)) Y1.contDiffOn.absolutelyContinuousOnInterval I2
    (by change ψ c*R c*deriv Y c=0;simp [zc]) (by change ψ d*R d*deriv Y d=0;simp [zd])
  simp only [zero_pow (by decide : 4≠0),mul_zero,zero_div,sub_zero,one_mul,one_pow] at pay
  have v:0≤1/(2*(2*δ)):=by positivity
  have P:=macro_flank_lower_order_power v1 rad1 (macro_flank_physical_rad_small v1) c1 c2 (show 0≤(2400:ℝ) by norm_num) c4
  have cutC:Continuous cut:=by
    have d1:=sc.continuous_deriv (by simp);have d2:=sc.continuous_iteratedDeriv 2 (by simp);have d3:=sc.continuous_iteratedDeriv 3 (by simp)
    have rd:=Rr.continuous_deriv (by decide);have rc:=Rr.continuous
    dsimp only [cut];fun_prop
  have defeq:defect=fun x=> -k^5*iteratedDeriv 2 Φ (k*(x-ξ)):=funext wave.2.1
  have dC:Continuous defect:=by rw [defeq];exact continuous_const.mul ((F.regular.continuous_iteratedDeriv 2 (by decide)).comp (continuous_const.mul (continuous_id.sub continuous_const)))
  have yc:Continuous (fun x=>(deriv Y x)^2):=Y1.continuous.pow 2
  have dc:Continuous (fun x=>ψ x^2*R x*defect x):=((sc.continuous.pow 2).mul Rr.continuous).mul dC
  have sI:IntervalIntegrable (fun x=>(deriv Y x)^2+cut x) volume c d:=(yc.add cutC).intervalIntegrable c d
  rw [intervalIntegral.integral_add sI (dc.intervalIntegrable c d),intervalIntegral.integral_add (yc.intervalIntegrable c d) (cutC.intervalIntegrable c d)]
  have E (x:ℝ):iteratedDeriv 2 Y x=deriv (deriv Y) x:=by rw [show 2=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one]
  simp_rw [E];change (∫ x in c..d,cut x)≤_ at cutB
  change (∫ x in c..d,Y x^2)≤_ at massB
  have waveB:(∫ x in c..d,ψ x^2*R x*defect x)≤2400*V*V^(4/3:ℝ):=wave.2.2
  change _≤(2*δ)/2*(∫ x in c..d,(deriv (deriv Y) x)^2)+1/(2*(2*δ))*(∫ x in c..d,Y x^2) at pay
  dsimp only [B,C₁,C₂,C₄] at P ⊢
  rw [show 2*(2*δ)=4*δ by ring] at pay v
  nlinarith only [pay,cutB,waveB,P,mul_le_mul_of_nonneg_left massB v]
end KS.Stability.ForwardPhase
