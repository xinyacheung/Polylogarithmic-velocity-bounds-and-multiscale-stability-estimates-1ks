import KS.Stability.SeparatedScales.ReceiverSelectedBox
import KS.Stability.SeparatedScales.ReceiverScheduledPhase
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- Each real retained coarse-marker interval supplies one bounded measurable
phase, attainments whenever the gate is active, and integral regularity of
its actual curvature. The chosen frozen wave precedes the receiver. -/
theorem separated_scale_receiver_scheduled_selection :
    ∀ᶠ M : ℝ in atTop,let h:=(M^(-(1/3:ℝ)))^4*M^(3/4:ℝ)
    let T:=h*M^(1/6000:ℝ)
    let rad:=h*M*M^(1/12000:ℝ)
    ∀ {Φ Ct} (_F:RitzModeLedger.FrozenReference Φ Ct)
    {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ} {D α:ℝ} (p:HLProtectedReceiver φ hφ M D α),1≤D →
    ∀ {last X:ℝ},last∈Icc p.start p.finish → |X-p.center last|≤3*p.width →
    let j:=p.layer
    let s:=last-2*T
    ∀ {a b:ℝ},last-T≤a → a≤b → b≤last → ∀ rp:0<rad,
    ∀ Y:ℝ→ℝ,ContinuousOn Y (Icc a b) → (∀ t∈Icc a b,|Y t-Y a|≤M*(t-a)) →
    (∀ t∈Ioo a b,let q:=t-s
      (j.u+2*j.age*M≤Y t-4*rad-2*h*M-M*q ∧ Y t+4*rad+2*h*M+M*q≤j.v-2*j.age*M) ∧
      MacroFlankRealWingOscillation j t (Y t) M h rad) →
    let z:=fun t=>Y t+j.speed*(t-j.epoch)
    let reach:=(M+|j.speed|)*(b-a)+3*rad
    let l:=z a-reach
    let u:=z a+reach
    let A:=fun t=>physicalTwoFlankHalfJump φ hφ rad rp t (z t)
    let m:=fun t=>physicalTwoFlankCenter φ hφ rad rp t (z t)
    let k:=fun t=>(A t)^(1/3:ℝ)
    let ψ:=fun t x=>macroFlankShapeCutoff rad (z t) x
    let G:=fun t Z=>∫ x in l..u,(ψ t x)^2*(physicalKSHeightSlope φ hφ t x-(m t+A t*Φ (k t*(x-Z))))^2/2
    let C:=fun ξ t=>∫ x in l..u,(iteratedDeriv 2 (ψ t*(physicalKSHeightSlope φ hφ t-(fun x=>m t+A t*Φ (k t*(x-ξ t))))) x)^2
    let a₀:=M^(1-1/1000000:ℝ)/16
    ∃ ξ:ℝ→ℝ,Measurable ξ ∧ (∀ t,ξ t∈Icc l u) ∧ IntervalIntegrable (C ξ) volume a b ∧
      IntervalIntegrable (fun t=>macroFlankAmplitudeGate a₀ (A t)*C ξ t) volume a b ∧
      ∀ t∈Ioo a b,a₀/2<A t → sInf (range (G t))=G t (ξ t) ∧ |ξ t-z t|≤rad/2 := by
  obtain ⟨J,j0,select⟩:=separated_scale_receiver_selected_box
  filter_upwards [separated_scale_receiver_scheduled_phase j0,separated_scale_receiver_powers] with M phase pow
  intro h T rad Φ Ct F φ hφ D α p d1 last X hlast hx j s a b lo ab hi rp Y cy travel wings z reach l u A m k ψ G C a₀
  have hm:=pow.1
  have vp:=zero_lt_one.trans_le hm
  obtain ⟨past,_,_,_,_⟩:=p.room last hlast X hx
  have age : 1≤j.age:=by rw [p.age];exact Real.one_le_rpow hm (zero_le_one.trans d1)
  change 0<last-j.age-4*(M^(-(1/3:ℝ)))^4 at past
  have small : T≤1/16:=by simpa only [T,h,show ((1/2:ℝ)/3000)=1/6000 by norm_num] using pow.2.2.2.2.1
  have ap : 0<a:=by linarith only [past,age,small,lo,pow_nonneg (Real.rpow_nonneg vp.le (-(1/3:ℝ))) 4]
  have floor : 0<a₀:=div_pos (Real.rpow_pos_of_pos vp _) (by norm_num)
  apply select F ap ab rp vp.le floor Y cy travel
  intro t ht mid
  let q:=t-s
  have qt:q∈Icc T (2*T):=by dsimp only [q,s];constructor <;> linarith only [lo,hi,ht.1,ht.2]
  have eq:s+q=t:=by dsimp only [q];ring
  have P:=phase p d1 hlast hx q (Y t) qt (by rw [eq];exact ht.2.trans_le hi) (wings t ht).1.1 (wings t ht).1.2
  rw [eq] at P
  have mid' : M^(1-1/1000000:ℝ)/32≤A t:=by
    change M^(1-1/1000000:ℝ)/16/2<A t at mid;linarith only [mid]
  exact P (wings t ht).2 rp mid'

end KS.Stability
