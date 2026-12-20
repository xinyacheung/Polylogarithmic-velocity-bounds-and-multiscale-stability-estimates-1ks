import KS.Stability.SeparatedScales.ReceiverGatedSquare
import KS.Stability.SeparatedScales.ReceiverClockTouch
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
local notation "κ₀" => (1/10000000000:ℝ)
local notation "α₀" => (3/10000000000:ℝ)
local notation "c₀" => (7/10000000000:ℝ)
local notation "d₀" => (2/1000000:ℝ)

def SeparatedGatedWindowEstimate (D Γ B C₀ : ℝ) (η : ℝ→ℝ) (J : ℝ) (Φ : ℝ→ℝ) : Prop :=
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
    ∀ (Rpos : 0<R) (rp : 0<rad),∀ {ι : Type*} (I : Finset ι) {a b : ℝ},a≤b →
    ∀ (start finish drift epoch : ι→ℝ) (Ypath ξ : ι→ℝ→ℝ),
    (∀ e∈I,a≤start e ∧ start e≤finish e ∧ finish e≤b) →
    (∀ e∈I,∀ t∈Icc (start e) (finish e),|Ypath e t-Ypath e (start e)|≤M*(t-start e)) →
    let mark:=fun e t=>Ypath e t+drift e*(t-epoch e)
    let reach:=fun e=>(M+|drift e|)*(finish e-start e)+3*rad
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
    a₀≤A e t → localizedPhysicalFlankFit φ hφ t (mark e t) rad rp 7 J 36 →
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
theorem separated_scale_receiver_gated_window_of_reference {Φ : ℝ→ℝ} {Ct : ℝ} (F : RitzModeLedger.FrozenReference Φ Ct)
    {D Γ B C₀ : ℝ} (D1 : 1≤D) (budget : 4+κ₀<D*(κ₀/2000)) (gp : 1≤Γ) (bp : 0≤B) (cp : 0≤C₀) :
    ∃ (η : ℝ→ℝ) (J : ℝ),η=(hLUnitBump:ℝ→ℝ) ∧ 0≤J ∧ ContDiff ℝ (⊤ : ℕ∞) η ∧ (∀ x,η x∈Icc (0:ℝ) 1) ∧ (∀ x,|x|≤1 → η x=1) ∧ (∀ x,2< |x| → η x=0) ∧
    SeparatedGatedWindowEstimate D Γ B C₀ η J Φ := by
  obtain ⟨η,J,unit,J0,cη,rangeη,flat,outside,ε,ep,em,floor,f1,S⟩:=separated_scale_receiver_gated_square_of_reference F D1 budget gp bp cp
  refine ⟨η,J,unit,J0,cη,rangeη,flat,outside,ε,ep,em,floor,f1,?_⟩
  intro φ hφ V₀ n amps M V1 high w j K h T W rad R Rpos rp ι I a b ab start finish drift epoch Ypath ξ times travel mark reach pre post U m A k ψ Sref Y energy a₀ charge cI sum
  have hm:=f1.trans high
  have vp:=zero_lt_one.trans_le hm
  have boxes (e:ι) (he:e∈I) : pre e≤post e:=by
    have d:=sub_nonneg.mpr (times e he).2.1
    have reach0 : 0≤reach e:=add_nonneg (mul_nonneg (add_nonneg vp.le (abs_nonneg _)) d) (by positivity)
    dsimp only [pre,post];linarith only [reach0]
  obtain ⟨bad,bm,fee,out⟩:=S V₀ n V1 high w Rpos rp I ab start finish pre post mark ξ times boxes cI sum
  refine ⟨bad,bm,fee,?_⟩
  intro t ht clean e he hab base width box i lab strip hit jump reg obj touch deep p dp z jet χ wt bnd slope mat Q col X
  obtain ⟨x₀,xI,hit₀,close,hot⟩:=hit
  let parent:=w.history (Fin.last n)
  have past:=parent.room t (w.time _ (mem_Icc_of_Ioo ht)) x₀ (w.space _ t (mem_Icc_of_Ioo ht) x₀ xI)
  have age : 0≤parent.layer.age:=by rw [parent.age];exact Real.rpow_nonneg vp.le _
  have ph : 0<t-parent.layer.age-4*(M^(-(1/3:ℝ)))^4:=past.1
  have tp : 0<t:=by linarith only [ph,age,pow_nonneg (Real.rpow_nonneg vp.le (-(1/3:ℝ))) 4]
  obtain ⟨lx,ux,_,min⟩:=separated_scale_receiver_clock_touch (a:=start e) (b:=finish e) (drift:=drift e) (epoch:=epoch e)
    (m:=m e t) (A:=A e t) (φ:=φ) (hφ:=hφ) tp hab rp vp.le (Ypath e) (travel e he) Φ η F.regular.continuous cη.continuous outside
  change pre e<mark e t-2*rad at lx
  change mark e t+2*rad<post e at ux
  have global:=(min (ξ e t)).1 touch
  have ll : pre e≤mark e t-rad:=by linarith only [lx,rp]
  have uu : mark e t+rad≤post e:=by linarith only [ux,rp]
  exact out t ht clean e he hab i lab strip ⟨x₀,xI,hit₀,close,hot⟩ jump reg global ll uu deep jet


theorem separated_scale_receiver_gated_window
    {D Γ B C₀ : ℝ} (D1 : 1≤D) (budget : 4+κ₀<D*(κ₀/2000)) (gp : 1≤Γ) (bp : 0≤B) (cp : 0≤C₀) :
    ∃ (η : ℝ→ℝ) (J : ℝ),η=(hLUnitBump:ℝ→ℝ) ∧ 0≤J ∧ ContDiff ℝ (⊤ : ℕ∞) η ∧ (∀ x,η x∈Icc (0:ℝ) 1) ∧ (∀ x,|x|≤1 → η x=1) ∧ (∀ x,2< |x| → η x=0) ∧
    ∃ (Φ : ℝ→ℝ) (Ct : ℝ),RitzModeLedger.FrozenReference Φ Ct ∧ SeparatedGatedWindowEstimate D Γ B C₀ η J Φ := by
  obtain ⟨Φ,Ct,F⟩:=RitzModeLedger.frozen_reference
  obtain ⟨η,J,unit,j0,regular,range,flat,outside,estimate⟩:=separated_scale_receiver_gated_window_of_reference F D1 budget gp bp cp
  exact ⟨η,J,unit,j0,regular,range,flat,outside,Φ,Ct,F,estimate⟩

end KS.Stability
