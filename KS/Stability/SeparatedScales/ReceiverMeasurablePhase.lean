import KS.Stability.SeparatedScales.ReceiverFrozenMinimizer
import KS.Stability.SeparatedScales.ReceiverClockTouch
import KS.Stability.DeepWings.ActualActivePhaseTrajectory
import KS.Stability.SeparatedScales.ReceiverMovingSamples
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
set_option maxHeartbeats 1500000

/-- On one retained marker lifetime the genuine two sampled amplitudes and the
named translating cutoff admit a measurable minimizing phase. On the active
interior that same phase attains the infimum of the fixed-box physical energy. -/
theorem separated_scale_receiver_measurable_phase :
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
    (∀ t∈Ioo a b,a₀/2<A t → localizedPhysicalFlankFit φ hφ t (z t) rad rp 7 J 36) →
    ∃ ξ:ℝ→ℝ,Measurable ξ ∧ (∀ t,ξ t∈Icc l u) ∧ ∀ t∈Ioo a b,a₀/2<A t → sInf (range (G t))=G t (ξ t) ∧ |ξ t-z t|≤rad/2 := by
  obtain ⟨η,J,unit,j0,cη,rangeη,flat,out,register⟩:=separated_scale_receiver_frozen_minimizer
  refine ⟨J,j0,?_⟩
  intro Φ Ct F φ hφ a b rad M drift epoch a₀ ap ab rp vp floor Y yc travel z reach l u A m k ψ G reg
  have zc:ContinuousOn z (Icc a b):=yc.add (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
  have inc(t:ℝ)(ht:t∈Icc a b):z t∈Icc l u:=by
    obtain ⟨left,right,_⟩:=separated_scale_receiver_clock_box (drift:=drift) (epoch:=epoch) rp vp Y travel η out t ht
    change l<z t-2*rad at left;change z t+2*rad<u at right
    exact ⟨by linarith only [left,rp],by linarith only [right,rp]⟩
  have lu:l≤u:=(inc a ⟨le_rfl,ab⟩).1.trans (inc a ⟨le_rfl,ab⟩).2
  obtain ⟨mc,ac⟩:=separated_scale_receiver_moving_samples (φ:=φ) (hφ:=hφ) ap ab lu z zc (fun {_} ht=>inc _ ht) rp
  change ContinuousOn m (Icc a b) at mc
  change ContinuousOn A (Icc a b) at ac
  have kc:ContinuousOn k (Icc a b):=(Real.continuous_rpow_const (by norm_num : (0:ℝ)≤1/3)).comp_continuousOn ac
  have cod (t x:ℝ):ψ t x=η ((x-z t)/rad):=by rw [unit,div_eq_inv_mul];rfl
  have Cψ:ContinuousOn (Function.uncurry ψ) (Icc a b ×ˢ (univ:Set ℝ)):=by
    have Z:=zc.comp continuous_fst.continuousOn (fun w (hw:w∈Icc a b ×ˢ (univ:Set ℝ))=>hw.1)
    have H:=cη.continuous.comp_continuousOn ((continuous_snd.continuousOn.sub Z).div_const rad)
    simpa only [Function.uncurry_def,cod,Function.comp_def,Pi.sub_apply] using H
  have off(t:ℝ)(ht:t∈Icc a b)(x:ℝ)(hx:x∉Icc l u):ψ t x=0:=by
    obtain ⟨left,right,_⟩:=separated_scale_receiver_clock_box (drift:=drift) (epoch:=epoch) rp vp Y travel η out t ht
    change l<z t-2*rad at left;change z t+2*rad<u at right
    rw [cod];apply out;rw [abs_div,abs_of_pos rp,lt_div_iff₀ rp]
    exact lt_of_not_ge (fun e=>hx ⟨by linarith only [left,(abs_le.mp e).1],by linarith only [right,(abs_le.mp e).2]⟩)
  let gate:=fun t=>if t∈Ioo a b ∧ a₀/2<A t then (1:ℝ) else 0
  have active(t:ℝ):0<gate t ↔ t∈Ioo a b ∧ a₀/2<A t:=by
    dsimp only [gate];split_ifs with h
    · exact iff_of_true zero_lt_one h
    · exact iff_of_false (lt_irrefl _) h
  have cube(t:ℝ)(big:a₀/2<A t): (k t)^3=A t:=by
    have pa:0<A t:=by linarith only [big,floor]
    dsimp only [k];rw [←Real.rpow_natCast _ 3,←Real.rpow_mul pa.le];norm_num
  have native:=actual_deep_wing_measurable_active_physical_phase φ hφ ap ab lu (by positivity : 0≤rad/2) m k z gate Φ ψ mc kc zc F.regular.continuous Cψ off
  obtain ⟨ξ,meas,sel⟩:=native (by
    intro t ht pos
    obtain ⟨inside,big⟩:=(active t).1 pos
    obtain ⟨⟨q,min⟩,where'⟩:=register F rp (reg t inside big)
    refine ⟨q,where' q min,?_⟩
    simpa only [cod,cube t big,sub_sub] using min)
  let clipped:=fun t=>(projIcc l u lu (ξ t):ℝ)
  have cm : Measurable clipped:=(continuous_subtype_val.comp (continuous_projIcc (h:=lu))).measurable.comp meas
  refine ⟨clipped,cm,fun t=>(projIcc l u lu (ξ t)).property,?_⟩
  intro t ht big
  obtain ⟨_,loc⟩:=register F rp (reg t ht big)
  have best:=sel t (mem_Icc_of_Ioo ht) ((active t).2 ⟨ht,big⟩)
  have act : ∀ Z,(∫ x,(η ((x-z t)/rad))^2*(physicalKSHeightSlope φ hφ t x-m t-A t*Φ (k t*(x-ξ t)))^2)≤∫ x,(η ((x-z t)/rad))^2*(physicalKSHeightSlope φ hφ t x-m t-A t*Φ (k t*(x-Z)))^2:=by
    simpa only [cod,cube t big,sub_sub] using best
  obtain ⟨_,_,_,touch⟩:=separated_scale_receiver_clock_touch (drift:=drift) (epoch:=epoch) (m:=m t) (A:=A t)
    (φ:=φ) (hφ:=hφ) (ap.trans ht.1) (mem_Icc_of_Ioo ht) rp vp Y travel Φ η F.regular.continuous cη.continuous out
  have located:=loc (ξ t) act
  obtain ⟨ll,uu,_⟩:=separated_scale_receiver_clock_box (drift:=drift) (epoch:=epoch) rp vp Y travel η out t (mem_Icc_of_Ioo ht)
  change l<z t-2*rad at ll;change z t+2*rad<u at uu
  change |ξ t-z t|≤rad/2 at located
  have within : ξ t∈Icc l u:=⟨by linarith only [ll,(abs_le.mp located).1,rp],by linarith only [uu,(abs_le.mp located).2,rp]⟩
  change _ ∧ |(projIcc l u lu (ξ t):ℝ)-z t|≤rad/2
  simp only [clipped,projIcc_of_mem lu within]
  refine ⟨?_,located⟩
  simpa only [G,cod] using (touch (ξ t)).2 act

end KS.Stability

