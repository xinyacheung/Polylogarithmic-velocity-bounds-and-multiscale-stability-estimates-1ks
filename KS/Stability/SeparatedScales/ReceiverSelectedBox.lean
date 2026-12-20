import KS.Stability.SeparatedScales.ReceiverMeasurablePhase
import KS.Stability.SeparatedScales.ReceiverSelectedCurvature
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
set_option maxHeartbeats 1500000

/-- On one retained marker lifetime the genuine two sampled amplitudes and the
named translating cutoff admit a measurable minimizing phase. On the active
interior that same phase attains the infimum of the fixed-box physical energy. -/
theorem separated_scale_receiver_selected_box :
    ∃ J:ℝ,0≤J ∧ ∀ {Φ Ct} (_F:RitzModeLedger.FrozenReference Φ Ct)
    {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ} {a b rad M drift epoch a₀:ℝ},
    0<a → a≤b → ∀ rp:0<rad,0≤M → 0<a₀ →
    ∀ Y:ℝ→ℝ,ContinuousOn Y (Icc a b) → (∀ t∈Icc a b,|Y t-Y a|≤M*(t-a)) →
    let z:=fun t=>Y t+drift*(t-epoch)
    let reach:=(M+|drift|)*(b-a)+3*rad
    let l:=z a-reach
    let u:=z a+reach
    let A:=fun t=>physicalTwoFlankHalfJump φ hφ rad rp t (z t)
    let m:=fun t=>physicalTwoFlankCenter φ hφ rad rp t (z t)
    let k:=fun t=>(A t)^(1/3:ℝ)
    let ψ:=fun t x=>macroFlankShapeCutoff rad (z t) x
    let G:=fun t Z=>∫ x in l..u,(ψ t x)^2*(physicalKSHeightSlope φ hφ t x-(m t+A t*Φ (k t*(x-Z))))^2/2
    let C:=fun ξ t=>∫ x in l..u,(iteratedDeriv 2 (ψ t*(physicalKSHeightSlope φ hφ t-(fun x=>m t+A t*Φ (k t*(x-ξ t))))) x)^2
    (∀ t∈Ioo a b,a₀/2<A t → localizedPhysicalFlankFit φ hφ t (z t) rad rp 7 J 36) →
    ∃ ξ:ℝ→ℝ,Measurable ξ ∧ (∀ t,ξ t∈Icc l u) ∧ IntervalIntegrable (C ξ) volume a b ∧
      IntervalIntegrable (fun t=>macroFlankAmplitudeGate a₀ (A t)*C ξ t) volume a b ∧ ∀ t∈Ioo a b,a₀/2<A t → sInf (range (G t))=G t (ξ t) ∧ |ξ t-z t|≤rad/2 := by
  obtain ⟨J,j0,select⟩:=separated_scale_receiver_measurable_phase
  refine ⟨J,j0,?_⟩
  intro Φ Ct F φ hφ a b rad M drift epoch a₀ ap ab rp vp floor Y yc travel z reach l u A m k ψ G C reg
  obtain ⟨ξ,meas,bound,best⟩:=select F ap ab rp vp floor Y yc travel reg
  have lu : l≤u:=(bound a).1.trans (bound a).2
  have zc:ContinuousOn z (Icc a b):=yc.add (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
  have out(x:ℝ)(hx:2< |x|):hLUnitBump x=0:=hLUnitBump.zero_of_le_dist (by change 2≤dist x 0;simpa only [Real.dist_eq,sub_zero] using hx.le)
  have inside:MapsTo z (Icc a b) (Icc l u):=by
    intro t ht
    obtain ⟨left,right,_⟩:=separated_scale_receiver_clock_box (drift:=drift) (epoch:=epoch) rp vp Y travel (hLUnitBump:ℝ→ℝ) out t ht
    change l<z t-2*rad at left;change z t+2*rad<u at right
    exact ⟨by linarith only [left,rp],by linarith only [right,rp]⟩
  obtain ⟨mc,ac⟩:=separated_scale_receiver_moving_samples (φ:=φ) (hφ:=hφ) ap ab lu z zc inside rp
  have costs:=separated_scale_receiver_selected_curvature (φ:=φ) (hφ:=hφ) (a₀:=a₀) (rad:=rad) ap ab lu lu
    hLUnitBump Φ hLUnitBump.contDiff (F.regular.of_le (by decide)) z m A ξ zc mc ac meas (fun t _=>bound t)
  have eq (t:ℝ) : ψ t=fun x=>hLUnitBump ((x-z t)/rad):=by funext x;rw [div_eq_inv_mul];rfl
  refine ⟨ξ,meas,bound,?_,?_,best⟩
  · simpa only [C,eq] using costs.1
  · simpa only [C,eq] using costs.2

end KS.Stability
