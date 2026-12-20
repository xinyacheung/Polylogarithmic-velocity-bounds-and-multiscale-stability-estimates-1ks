import KS.Stability.SeparatedScales.ForwardPhaseLowOrderSchedule
import KS.Stability.Flanks.JumpShortSource
open Set MeasureTheory Filter Metric
namespace KS.Stability.ForwardPhase
open ShotIntegerCertificate RitzModeLedger

def ShortPhysicalLowOrderCosts (Φ:ℝ→ℝ) (J δ B:ℝ):Prop:=
    ∀ {V k c d t y ξ s finish E K:ℝ},1≤V → 0<k → k^3≤V →
    ∀ {φ:H1} {hφ} (j jshort:PhysicalFiniteHeightLayer φ hφ),let h:=(V^(-(1/3:ℝ)))^4*V^(3/4:ℝ)
    let rad:=h*V*V^(1/12000:ℝ)
    ∀ rp:0<rad,let mark:=y+j.speed*(t-j.epoch)
    let ψ:=macroFlankShapeCutoff rad mark
    let m:=physicalTwoFlankCenter φ hφ rad rp t mark
    let U:=physicalKSHeightSlope φ hφ t
    let S:=fun x=>m+k^3*Φ (k*(x-ξ))
    let R:=fun x=>U x-S x
    let Y:=fun x=>ψ x*R x
    let cut:=fun x=>6*(deriv ψ x)^2*(deriv R x)^2-
      ((deriv ψ x)^2+4*deriv ψ x*iteratedDeriv 3 ψ x+3*(iteratedDeriv 2 ψ x)^2)*(R x)^2
    let defect:=fun x=> -iteratedDeriv 4 S x-iteratedDeriv 2 S x-(S x-m)*deriv S x
    c≤mark-2*rad → mark+2*rad≤d →
    j.u≤y-2*rad → y+2*rad≤j.v → t∈Icc (s-h) finish →
    K=J*V^(4/3:ℝ) → MacroFlankClosedSlope jshort K → MacroFlankShortSource j jshort s finish h V E K →
    (∫ x in c..d,(deriv Y x)^2+cut x+ψ x^2*R x*defect x)≤
      δ*(∫ x in c..d,(iteratedDeriv 2 Y x)^2)+B*V^(3-2/24000:ℝ)

theorem short_low_costs {Φ:ℝ→ℝ} {J δ B:ℝ} (H:PhysicalLowOrderCosts Φ J δ B) :
    ShortPhysicalLowOrderCosts Φ J δ B:=by
  intro V k c d t y ξ s finish E K v1 kp ku φ hφ j jshort h rad rp mark ψ m U S R Y cut defect left right yl yr tj KJ jet source
  have ht:t∈Icc jshort.a jshort.b:=by rwa [source.first,source.last]
  let move:=j.speed*(t-j.epoch)
  have coord (x:ℝ) (hx:|x-mark|≤2*rad):x-move∈Icc jshort.u jshort.v:=by
    obtain ⟨hl,hr⟩:=abs_le.mp hx
    dsimp only [mark] at hl hr
    rw [source.lower,source.upper];dsimp only [move];exact ⟨by linarith,by linarith⟩
  have eq (x:ℝ):x-move+jshort.speed*(t-jshort.epoch)=x:=by rw [source.speed,source.epoch];dsimp only [move];ring
  have amplitude (x:ℝ) (hx:|x-mark|≤2*rad):|U x-j.speed|≤V:=by
    have D:=source.cap t ht (x-move) (coord x hx)
    change |U (x-move+jshort.speed*(t-jshort.epoch))-jshort.speed|≤V at D
    rwa [eq,source.speed] at D
  have derivative (x:ℝ) (_:x∈Icc c d) (hx:|x-mark|≤2*rad):|deriv U x|≤J*V^(4/3:ℝ):=by
    have D:=jet t ht (x-move) (coord x hx);rw [eq,KJ] at D;exact D
  exact H (φ:=φ) (hφ:=hφ) (ξ:=ξ) (frame:=j.speed) (mark:=mark) v1 kp ku (source.positive.trans_le ht.1) rp left right amplitude derivative

theorem joint_frozen_short_low_order_schedule :
    ∃ p∈closedBall centerP (1/10^10:ℝ),shotFull 0 z 0 p=1 ∧ shotFull 0 z 2 p=0 ∧
    ∃ Ct C:ℝ,FrozenReference (profile p) Ct ∧ 0<C ∧ PhysicalShapeBox (profile p) C ∧
    ∀ {J δ:ℝ},0≤J → 0<δ → ∃ B:ℝ,0≤B ∧ ShortPhysicalLowOrderCosts (profile p) J δ B ∧
      ∀ {ι:Type} (I:Finset ι) {V G:ℝ},1≤V →
      let h:=(V^(-(1/3:ℝ)))^4*V^(3/4:ℝ)
      let T:=h*V^(1/6000:ℝ)
      let rad:=h*V*V^(1/12000:ℝ)
      ∀ lo hi:ι→ℝ,(I.card:ℝ)*(V^2*rad)≤G*T*V^(3-1/24000:ℝ) → (∀ i∈I,hi i-lo i≤T) →
      (∑ i∈I,∫ _t in lo i..hi i,B*V^(3-2/24000:ℝ))≤G*B*T*V^(3-1/24000:ℝ):=by
  obtain ⟨p,hp,p0,p2,Ct,C,F,cp,box,H⟩:=joint_frozen_low_order_schedule
  refine ⟨p,hp,p0,p2,Ct,C,F,cp,box,?_⟩
  intro J δ jp dp;obtain ⟨B,bp,cost,sum⟩:=H jp dp
  exact ⟨B,bp,short_low_costs cost,sum⟩
end KS.Stability.ForwardPhase
