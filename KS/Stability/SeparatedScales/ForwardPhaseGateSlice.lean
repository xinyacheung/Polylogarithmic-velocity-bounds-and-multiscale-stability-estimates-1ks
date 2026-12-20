import KS.Stability.SeparatedScales.ForwardPhaseGateFee
open Set MeasureTheory Filter
namespace KS.Stability.ForwardPhase
open RitzModeLedger

theorem physical_gate_slice {Φ:ℝ→ℝ} {Ct C B J:ℝ} (F:FrozenReference Φ Ct) (bp:0≤B)
    (box:PhysicalShapeBox Φ C) (cost:PhysicalLowOrderCosts Φ J (19/200) B)
    {φ:H1} {hφ} {V k t frame mark ξ l r gate dm da speed tr:ℝ} (v1:1≤V) (kp:0<k) (tp:0<t)
    (g0:0≤gate) (g1:gate≤1) (tr0:0≤tr):
    let h:=(V^(-(1/3:ℝ)))^4*V^(3/4:ℝ)
    let rad:=h*V*V^(1/12000:ℝ)
    ∀ rp:0<rad,let m:=physicalTwoFlankCenter φ hφ rad rp t mark
    let A:=physicalTwoFlankHalfJump φ hφ rad rp t mark
    let ψ:=macroFlankShapeCutoff rad mark
    let χ:=ψ*ψ
    let U:=physicalKSHeightSlope φ hφ t
    let S:=fun q x=>m+k^3*Φ (k*(x-q))
    let R:=fun x=>U x-S ξ x
    let Y:=ψ*R
    let G:=fun q=>∫ x in l..r,ψ x^2*(U x-S q x)^2/2
    let rank:=((5*C*rankMoment Φ)^2/4)*rad*V^(2-2/24000:ℝ)
    let low:=B*V^(3-2/24000:ℝ)
    let cur:=∫ x in l..r,(iteratedDeriv 2 Y x)^2
    let X:=gate*(∫ x in l..r,(ψ x)^2*|R x|)
    l≤mark-2*rad → mark+2*rad≤r → A=k^3 → sInf (range G)=G ξ →
    (∀ x,|x-mark|≤2*rad → |U x-frame|≤V) →
    (∀ x∈Icc l r,|x-mark|≤2*rad → |deriv U x|≤J*V^(4/3:ℝ)) →
    (∫ x in l..r,deriv χ x*(R x)^2*((S ξ x-speed)/2+R x/3))≤tr →
    (19/100:ℝ)*cur≤(∫ x in l..r,(iteratedDeriv 2 Y x)^2+deriv (S ξ) x*(Y x)^2/2)+rank ∧
    gate*rawShapeFee ψ U (S ξ) m ξ k dm da speed rank l r Φ≤rank+low+tr+(|dm|+102*|da|)*X+gate*(19/200)*cur:=by
  intro h rad rp m A ψ χ U S R Y G rank low cur X left right amp touch cap jet trans
  have vp:=zero_lt_one.trans_le v1
  obtain ⟨_,Aj,center⟩:=macro_flank_physical_center_caps (φ:=φ) (hφ:=hφ) (lab:=mark) tp rp cap
  change |A|≤V at Aj
  have ku:k^3≤V:=by rw [←amp];exact (le_abs_self _).trans Aj
  obtain ⟨_,_,shape⟩:=macro_flank_shape_cutoff
  obtain ⟨sc,_,_,_,off,_,_,_⟩:=shape (rad:=rad) (h:=rad/40) (V:=1) rp (by positivity) (by norm_num) (by linarith) mark
  have residual (x:ℝ) (_:x∈Icc l r) (active:ψ x≠0):|U x-S ξ x|≤(3+(2:ℝ))*V:=by
    have hc:|x-mark|≤2*rad:=le_of_not_gt (fun h=>active (off x h.le))
    have cm:|U x-m|≤2*V:=center x hc
    change |U x-(m+k^3*Φ (k*(x-ξ)))|≤_;rw [←sub_sub]
    apply (abs_sub _ _).trans;rw [abs_mul,abs_of_nonneg (pow_nonneg kp.le 3)]
    linarith only [cm,vp.le,mul_le_mul ku (F.amplitude (k*(x-ξ))) (abs_nonneg _) vp.le]
  have sp:=box (Z:=2) (κ:=19/200) (δ:=19/200) v1 kp ku (by norm_num) tp (by norm_num) (φ:=φ) (hφ:=hφ) left right touch residual
  have lo:=cost (frame:=frame) (mark:=mark) (ξ:=ξ) v1 kp ku tp (φ:=φ) (hφ:=hφ) rp left right cap jet
  have lr:l≤r:=by linarith
  have positive:0≤rank+low:=by dsimp only [rank,low];positivity
  refine ⟨?_,?_⟩
  · rw [show (19/200:ℝ)+19/200=19/100 by norm_num,show (3:ℝ)+2=5 by norm_num] at sp;exact sp
  · apply raw_gate_fee (k:=k) (ξ:=ξ) (m:=m) (speed:=speed) (dm:=dm) (da:=da) F tp lr g0 g1 positive tr0 ψ (sc.of_le (by norm_num)) _ trans
    change (∫ x in l..r,(deriv Y x)^2+
      (6*(deriv ψ x)^2*(deriv R x)^2-((deriv ψ x)^2+4*deriv ψ x*iteratedDeriv 3 ψ x+3*(iteratedDeriv 2 ψ x)^2)*(R x)^2)+
      (ψ x*ψ x)*R x*(-iteratedDeriv 4 (S ξ) x-iteratedDeriv 2 (S ξ) x-(S ξ x-m)*deriv (S ξ) x))≤(19/200)*cur+low
    simp_rw [←sq] 
    exact lo
end KS.Stability.ForwardPhase
