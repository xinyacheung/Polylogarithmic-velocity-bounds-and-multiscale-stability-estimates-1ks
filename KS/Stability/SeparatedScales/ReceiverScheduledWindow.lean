import KS.Stability.SeparatedScales.ReceiverGatedWindow
import KS.Stability.SeparatedScales.ReceiverScheduledPhase
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
local notation "κ₀" => (1/10000000000:ℝ)
local notation "α₀" => (3/10000000000:ℝ)
local notation "c₀" => (7/10000000000:ℝ)
local notation "d₀" => (2/1000000:ℝ)

def SeparatedScheduledWindowEstimate (D Γ B C₀ : ℝ) (η : ℝ→ℝ) (_J : ℝ) (Φ : ℝ→ℝ) : Prop :=
    ∃ ε : ℝ,0<ε ∧ 4*ε≤1/4 ∧ ∃ stop : ℝ,1≤stop ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (V₀ : ℝ) (n : ℕ),let amps:=scaleAmplitude V₀ (κ₀/2000)
    let M:=amps n
    1≤V₀ → stop≤M → ∀ w : JointWallPhysicalReceiverWindow φ hφ amps n D α₀,
    let j:=fun i=>(w.history i).layer
    let K:=M^(1-c₀)
    let h:=(M^(-(1/3:ℝ)))^4*M^(3/4:ℝ)
    let T:=h*M^((1/2:ℝ)/3000)
    let W:=4096*Γ*(M*T)
    let rad:=h*M*M^((1/2:ℝ)/6000)
    let R:=M^(-1/3+d₀)
    let parent:=w.history (Fin.last n)
    let lastLayer:=parent.layer
    ∀ last X₀ : ℝ,last∈Icc parent.start parent.finish → |X₀-parent.center last|≤3*parent.width →
    let s:=last-2*T
    ∀ (Rpos : 0<R) (rp : 0<rad),∀ {ι : Type*} (I : Finset ι) {a b : ℝ},a≤b →
    ∀ (start finish : ι→ℝ) (Ypath ξ : ι→ℝ→ℝ),
    (∀ e∈I,a≤start e ∧ start e≤finish e ∧ finish e≤b) →
    (∀ e∈I,∀ t∈Icc (start e) (finish e),|Ypath e t-Ypath e (start e)|≤M*(t-start e)) →
    let mark:=fun e t=>Ypath e t+lastLayer.speed*(t-lastLayer.epoch)
    let reach:=fun e=>(M+|lastLayer.speed|)*(finish e-start e)+3*rad
    let pre:=fun e=>mark e (start e)-reach e
    let post:=fun e=>mark e (start e)+reach e
    let U:=physicalKSHeightSlope φ hφ
    let m:=fun e t=>physicalTwoFlankCenter φ hφ rad rp t (mark e t)
    let A:=fun e t=>physicalTwoFlankHalfJump φ hφ rad rp t (mark e t)
    let k:=fun e t=>(A e t)^(1/3:ℝ)
    let ψ:=fun e t x=>η ((x-mark e t)/rad)
    let Sref:=fun e t x=>m e t+A e t*Φ (k e t*(x-ξ e t))
    let Y:=fun e t=>(ψ e t)*(U t-Sref e t)
    let energy:=fun e t=>∫ x in pre e..post e,(iteratedDeriv 2 (Y e t) x)^2
    let a₀:=M^(1-(1/1000000:ℝ))/16
    let charge:=fun e t=>macroFlankAmplitudeGate a₀ (A e t)*energy e t
    (∀ e∈I,IntervalIntegrable (charge e) volume (start e) (finish e)) →
    (∑ e∈I,∫ t in start e..finish e,charge e t)≤C₀*(b-a)*M^(3-1/28000:ℝ) →
    ∃ bad : Set ℝ,MeasurableSet bad ∧
      B*M^(4/3+4*c₀)*((volume.restrict (Ioc a b)).real bad)≤
        3*(M^(4/3-α₀-2*κ₀)/512)/8*(b-a) ∧
    ∀ t∈Ioo w.a w.b,t∉bad → ∀ e∈I,t∈Icc (start e) (finish e) →
    let base:=w.L t
    let width:=w.D t
    let box:=Icc base (base+width)
    ∀ (i : ℤ) (lab : ℝ),(∀ x∈box,|x-lab|≤3*W) →
    (∃ x∈box,macroFlankLatticeHat R i x≠0 ∧ |x-mark e t|≤h*M ∧ ¬receiverWeakFlankPoint φ hφ c₀ d₀ M t x) →
    a₀≤A e t → let u:=t-s
    u∈Icc T (2*T) →
    lastLayer.u+2*lastLayer.age*M≤Ypath e t-4*rad-2*h*M-M*u →
    Ypath e t+4*rad+2*h*M+M*u≤lastLayer.v-2*lastLayer.age*M →
    MacroFlankRealWingOscillation lastLayer t (Ypath e t) M h rad →
    let obj:=fun Z=>∫ x in pre e..post e,(ψ e t x)^2*(U t x-(m e t+A e t*Φ (k e t*(x-Z))))^2/2
    sInf (range obj)=obj (ξ e t) →
    (∀ x∈Ioo base (base+width),(j (Fin.last n)).age*M^(2-κ₀)/2≤(j (Fin.last n)).bareObservation 0 0 t x) →
    ∀ {p dp z : CellL2},CellZeroTraceJet p dp z →
    let χ:=macroFlankLatticeHat R i
    let wt:=physicalTwoFlankWeight φ hφ R Rpos K (31/25) (5/4)
    let b:=fun x=> -(Real.log (wt t x))/2
    let S:=fun x=>deriv (fun y=>∑ i,(j i).observe 0 0 y t) x+deriv b x
    let mat:=fun x=>(deriv (fun s=>wt s x) t+U t x*deriv (wt t) x)/(2*wt t x)
    let Q:=fun x=>physicalFiniteSignedWeakPressure j 0 0 (t,x)+mat x
    let col:=fun x=>Real.exp ((∑ i,(j i).observe 0 0 x t)+b x)*((Real.sqrt width)⁻¹*jetRep z ((x-base)/width))
    let X:=fun x=>χ x*col x
    macroFlankForm S Q X+4*ε*(∫ x,(deriv (deriv X) x)^2)≤ -(M^(4/3-α₀-2*κ₀)/512)*(∫ x,(X x)^2)

/-- The good-time strong patch: the same minimizing phase, a true macro flank sample,
and one physical curvature clock supply the full signed energy of the registered grid cell. -/
theorem separated_scale_receiver_scheduled_window_of_reference {Φ : ℝ→ℝ} {Ct : ℝ} (F : RitzModeLedger.FrozenReference Φ Ct)
    {D Γ B C₀ : ℝ} (D1 : 1≤D) (budget : 4+κ₀<D*(κ₀/2000)) (gp : 1≤Γ) (bp : 0≤B) (cp : 0≤C₀) :
    ∃ (η : ℝ→ℝ) (J : ℝ),η=(hLUnitBump:ℝ→ℝ) ∧ 0≤J ∧ ContDiff ℝ (⊤ : ℕ∞) η ∧ (∀ x,η x∈Icc (0:ℝ) 1) ∧ (∀ x,|x|≤1 → η x=1) ∧ (∀ x,2< |x| → η x=0) ∧
    SeparatedScheduledWindowEstimate D Γ B C₀ η J Φ := by
  obtain ⟨η,J,unit,J0,cη,rangeη,flat,outside,ε,ep,em,floor,f1,S⟩:=separated_scale_receiver_gated_window_of_reference F D1 budget gp bp cp
  obtain ⟨mP,phase⟩:=eventually_atTop.1 (separated_scale_receiver_scheduled_phase J0)
  refine ⟨η,J,unit,J0,cη,rangeη,flat,outside,ε,ep,em,max floor mP,f1.trans (le_max_left ..),?_⟩
  intro φ hφ V₀ n amps M V1 high w j K h T W rad R parent lastLayer last X₀ hlast hX s Rpos rp ι I a b ab start finish Ypath ξ times travel mark reach pre post U m A k ψ Sref Y energy a₀ charge cI sum
  have hi:=(le_max_left ..).trans high
  have hm:=f1.trans hi
  have vp:=zero_lt_one.trans_le hm
  obtain ⟨bad,bm,fee,out⟩:=S V₀ n V1 hi w Rpos rp I ab start finish (fun _=>lastLayer.speed) (fun _=>lastLayer.epoch) Ypath ξ times travel cI sum
  let μ:=(volume : Measure ℝ).restrict (Ioc a b)
  have noend : ∀ᵐ t ∂μ,t≠last:=(μ.ae_ne last)
  have same : μ.real (bad∪{last})=μ.real bad:=by
    apply congrArg ENNReal.toReal;apply measure_congr
    filter_upwards [noend] with t ht
    simp [ht]
  refine ⟨bad∪{last},bm.union (measurableSet_singleton last),?_,?_⟩
  · rw [show (volume.restrict (Ioc a b)).real (bad∪{last})=(volume.restrict (Ioc a b)).real bad from same];exact fee
  · intro t ht clean e he hab base width box i lab strip hit jump u hu left right wings obj touch deep p dp z jet χ wt bnd slope mat Q col Z
    have neq : t≠last:=fun e=>clean (Or.inr (mem_singleton_iff.mpr e))
    have endp : t≤last:=by dsimp only [u,s] at hu;linarith only [hu.2]
    have eq : s+u=t:=by dsimp only [u];ring
    have full:=phase M ((le_max_right ..).trans high) parent D1 hlast hX u (Ypath e t)
    have tconv : ((1/2:ℝ)/3000)=1/6000:=by norm_num
    have rconv : ((1/2:ℝ)/6000)=1/12000:=by norm_num
    simp only [←tconv,←rconv] at full
    change u∈Icc T (2*T) → s+u<last →
      lastLayer.u+2*lastLayer.age*M≤Ypath e t-4*rad-2*h*M-M*u →
      Ypath e t+4*rad+2*h*M+M*u≤lastLayer.v-2*lastLayer.age*M →
      MacroFlankRealWingOscillation lastLayer (s+u) (Ypath e t) M h rad →
      ∀ p:0<rad,M^(1-1/1000000:ℝ)/32≤physicalTwoFlankHalfJump φ hφ rad p (s+u) (Ypath e t+lastLayer.speed*(s+u-lastLayer.epoch)) →
      localizedPhysicalFlankFit φ hφ (s+u) (Ypath e t+lastLayer.speed*(s+u-lastLayer.epoch)) rad p 7 J 36 at full
    rw [eq] at full
    have small : M^(1-1/1000000:ℝ)/32≤A e t:=by change M^(1-1/1000000:ℝ)/16≤A e t at jump;linarith only [jump,Real.rpow_nonneg vp.le (1-1/1000000:ℝ)]
    have reg:=full hu (lt_of_le_of_ne endp neq) left right wings rp small
    exact out t ht (fun hb=>clean (Or.inl hb)) e he hab i lab strip hit jump reg touch deep jet


theorem separated_scale_receiver_scheduled_window
    {D Γ B C₀ : ℝ} (D1 : 1≤D) (budget : 4+κ₀<D*(κ₀/2000)) (gp : 1≤Γ) (bp : 0≤B) (cp : 0≤C₀) :
    ∃ (η : ℝ→ℝ) (J : ℝ),η=(hLUnitBump:ℝ→ℝ) ∧ 0≤J ∧ ContDiff ℝ (⊤ : ℕ∞) η ∧ (∀ x,η x∈Icc (0:ℝ) 1) ∧ (∀ x,|x|≤1 → η x=1) ∧ (∀ x,2< |x| → η x=0) ∧
    ∃ (Φ : ℝ→ℝ) (Ct : ℝ),RitzModeLedger.FrozenReference Φ Ct ∧ SeparatedScheduledWindowEstimate D Γ B C₀ η J Φ := by
  obtain ⟨Φ,Ct,F⟩:=RitzModeLedger.frozen_reference
  obtain ⟨η,J,unit,j0,regular,range,flat,outside,estimate⟩:=separated_scale_receiver_scheduled_window_of_reference F D1 budget gp bp cp
  exact ⟨η,J,unit,j0,regular,range,flat,outside,Φ,Ct,F,estimate⟩

end KS.Stability
