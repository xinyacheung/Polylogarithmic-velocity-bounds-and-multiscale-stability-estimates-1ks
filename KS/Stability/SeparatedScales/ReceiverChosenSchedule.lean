import KS.Stability.SeparatedScales.ReceiverScheduledWindow
import KS.Stability.SeparatedScales.ReceiverScheduledSelection
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
local notation "κ₀" => (1/10000000000:ℝ)
local notation "α₀" => (3/10000000000:ℝ)
local notation "c₀" => (7/10000000000:ℝ)
local notation "d₀" => (2/1000000:ℝ)

/-- The good-time strong patch: the same minimizing phase, a true macro flank sample,
and one physical curvature clock supply the full signed energy of the registered grid cell. -/
theorem separated_scale_receiver_chosen_schedule {Φ:ℝ→ℝ} {Ct:ℝ} (F:RitzModeLedger.FrozenReference Φ Ct)
    {D Γ B C₀ : ℝ} (D1 : 1≤D) (budget : 4+κ₀<D*(κ₀/2000)) (gp : 1≤Γ) (bp : 0≤B) (cp : 0≤C₀) :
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
    ∀ (start finish : ι→ℝ) (Ypath : ι→ℝ→ℝ),
    (∀ e∈I,a≤start e ∧ start e≤finish e ∧ finish e≤b) →
    (∀ e∈I,last-T≤start e ∧ finish e≤last ∧ ContinuousOn (Ypath e) (Icc (start e) (finish e))) →
    (∀ e∈I,∀ t∈Icc (start e) (finish e),|Ypath e t-Ypath e (start e)|≤M*(t-start e)) →
    (∀ e∈I,∀ t∈Ioo (start e) (finish e),let q:=t-s
      (lastLayer.u+2*lastLayer.age*M≤Ypath e t-4*rad-2*h*M-M*q ∧ Ypath e t+4*rad+2*h*M+M*q≤lastLayer.v-2*lastLayer.age*M) ∧
      MacroFlankRealWingOscillation lastLayer t (Ypath e t) M h rad) →
    let mark:=fun e t=>Ypath e t+lastLayer.speed*(t-lastLayer.epoch)
    let reach:=fun e=>(M+|lastLayer.speed|)*(finish e-start e)+3*rad
    let pre:=fun e=>mark e (start e)-reach e
    let post:=fun e=>mark e (start e)+reach e
    let U:=physicalKSHeightSlope φ hφ
    let m:=fun e t=>physicalTwoFlankCenter φ hφ rad rp t (mark e t)
    let A:=fun e t=>physicalTwoFlankHalfJump φ hφ rad rp t (mark e t)
    let k:=fun e t=>(A e t)^(1/3:ℝ)
    let ψ:=fun e t x=>macroFlankShapeCutoff rad (mark e t) x
    ∃ ξ:ι→ℝ→ℝ,(∀ e∈I,Measurable (ξ e) ∧ ∀ t,ξ e t∈Icc (pre e) (post e)) ∧
    let Sref:=fun e t x=>m e t+A e t*Φ (k e t*(x-ξ e t))
    let Y:=fun e t=>(ψ e t)*(U t-Sref e t)
    let energy:=fun e t=>∫ x in pre e..post e,(iteratedDeriv 2 (Y e t) x)^2
    let a₀:=M^(1-(1/1000000:ℝ))/16
    let charge:=fun e t=>macroFlankAmplitudeGate a₀ (A e t)*energy e t
    (∀ e∈I,IntervalIntegrable (energy e) volume (start e) (finish e) ∧ IntervalIntegrable (charge e) volume (start e) (finish e)) ∧
    (∀ e∈I,∀ t∈Ioo (start e) (finish e),a₀/2<A e t → let G:=fun Z=>∫ x in pre e..post e,(ψ e t x)^2*(U t x-(m e t+A e t*Φ (k e t*(x-Z))))^2/2
      sInf (range G)=G (ξ e t) ∧ |ξ e t-mark e t|≤rad/2) ∧
    ((∑ e∈I,∫ t in start e..finish e,charge e t)≤C₀*(b-a)*M^(3-1/28000:ℝ) →
    ∃ bad : Set ℝ,MeasurableSet bad ∧
      B*M^(4/3+4*c₀)*((volume.restrict (Ioc a b)).real bad)≤
        3*(M^(4/3-α₀-2*κ₀)/512)/8*(b-a) ∧
    ∀ t∈Ioo w.a w.b,t∉bad → ∀ e∈I,t∈Icc (start e) (finish e) →
    let base:=w.L t
    let width:=w.D t
    let box:=Icc base (base+width)
    ∀ (i : ℤ) (lab : ℝ),(∀ x∈box,|x-lab|≤3*W) →
    (∃ x∈box,macroFlankLatticeHat R i x≠0 ∧ |x-mark e t|≤h*M ∧ ¬receiverWeakFlankPoint φ hφ c₀ d₀ M t x) →
    a₀≤A e t →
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
    macroFlankForm S Q X+4*ε*(∫ x,(deriv (deriv X) x)^2)≤ -(M^(4/3-α₀-2*κ₀)/512)*(∫ x,(X x)^2)) := by
  classical
  obtain ⟨η,J,unit,j0,cη,rangeη,flat,outside,ε,ep,em,floor,f1,S⟩:=separated_scale_receiver_scheduled_window_of_reference F D1 budget gp bp cp
  obtain ⟨mP,select⟩:=eventually_atTop.1 separated_scale_receiver_scheduled_selection
  refine ⟨ε,ep,em,max floor mP,f1.trans (le_max_left ..),?_⟩
  intro φ hφ V₀ n amps M V1 high w j K h T W rad R parent lastLayer last X₀ hlast hX s Rpos rp ι I a b ab start finish Ypath times geo travel wings mark reach pre post U m A k ψ
  have hi:=(le_max_left ..).trans high
  have hm:=f1.trans hi
  have vp:=zero_lt_one.trans_le hm
  let a₀:=M^(1-1/1000000:ℝ)/16
  let C:=fun (e:ι) (ξ:ℝ→ℝ) t=>∫ x in pre e..post e,(iteratedDeriv 2 ((ψ e t)*(U t-(fun x=>m e t+A e t*Φ (k e t*(x-ξ t)))) ) x)^2
  let G:=fun (e:ι) t Z=>∫ x in pre e..post e,(ψ e t x)^2*(U t x-(m e t+A e t*Φ (k e t*(x-Z))))^2/2
  let good:=fun (e:ι) (ξ:ℝ→ℝ)=>(Measurable ξ ∧ ∀ t,ξ t∈Icc (pre e) (post e)) ∧ IntervalIntegrable (C e ξ) volume (start e) (finish e) ∧
    IntervalIntegrable (fun t=>macroFlankAmplitudeGate a₀ (A e t)*C e ξ t) volume (start e) (finish e) ∧
    ∀ t∈Ioo (start e) (finish e),a₀/2<A e t → sInf (range (G e t))=G e t (ξ t) ∧ |ξ t-mark e t|≤rad/2
  have pick(e:ι)(he:e∈I):∃ ξ,good e ξ:=by
    obtain ⟨lo,up,cy⟩:=geo e he
    have one:=@select M ((le_max_right ..).trans high)
    have q:=one F parent D1 hlast hX (a:=start e) (b:=finish e)
    have tconv : ((1/2:ℝ)/3000)=1/6000:=by norm_num
    have rconv : ((1/2:ℝ)/6000)=1/12000:=by norm_num
    simp only [←tconv,←rconv] at q
    obtain ⟨ξ,meas,bounded,ci,gi,sel⟩:=q lo (times e he).2.1 up rp (Ypath e) cy (travel e he) (wings e he)
    exact ⟨ξ,⟨meas,bounded⟩,ci,gi,sel⟩
  let ξ:=fun e=>if he:e∈I then (pick e he).choose else fun _=>0
  have selected(e:ι)(he:e∈I):good e (ξ e):=by simp only [ξ,dite_eq_left he];exact (pick e he).choose_spec
  refine ⟨ξ,fun e he=>(selected e he).1,?_⟩
  intro Sref Y energy a₀' charge
  refine ⟨fun e he=>⟨(selected e he).2.1,(selected e he).2.2.1⟩,fun e he=>(selected e he).2.2.2,?_⟩
  intro sum
  have eq (e:ι)(t x:ℝ):η ((x-mark e t)/rad)=ψ e t x:=by rw [unit,div_eq_inv_mul];rfl
  have native:=S V₀ n V1 hi w last X₀ hlast hX Rpos rp I ab start finish Ypath ξ times travel
  have idem : (fun e t x=>η ((x-mark e t)/rad))=ψ:=by funext e t x;exact eq e t x
  have bumpEq (r x z:ℝ):hLUnitBump ((x-z)/r)=macroFlankShapeCutoff r z x:=by rw [div_eq_inv_mul];rfl
  simp only [unit,bumpEq] at native
  obtain ⟨bad,bm,fee,out⟩:=native (fun e he=>(selected e he).2.2.1) sum
  let ends:Set ℝ:=↑(I.image start ∪ I.image finish)
  let μ:=(volume:Measure ℝ).restrict (Ioc a b)
  have ef:ends.Finite:=Finset.finite_toSet _
  have none:∀ᵐ t ∂μ,t∉ends:=by
    rw [ae_iff];simpa only [not_not,ofPred_mem_eq] using ef.measure_zero μ
  have same:μ.real (bad∪ends)=μ.real bad:=by
    apply congrArg ENNReal.toReal;apply measure_congr
    filter_upwards [none] with t ht;simp [ht]
  refine ⟨bad∪ends,bm.union ef.measurableSet,?_,?_⟩
  · rw [show (volume.restrict (Ioc a b)).real (bad∪ends)=(volume.restrict (Ioc a b)).real bad from same];exact fee
  · intro t ht clean e he hab base width box i lab strip hit jump deep p dp z jet χ wt bnd slope mat Q col Z
    have no₁ : t≠start e:=fun eq=>clean (Or.inr (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨e,he,eq.symm⟩))))
    have no₂ : t≠finish e:=fun eq=>clean (Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨e,he,eq.symm⟩))))
    have inside : t∈Ioo (start e) (finish e):=⟨lt_of_le_of_ne hab.1 no₁.symm,lt_of_le_of_ne hab.2 no₂⟩
    have qtime : t-s∈Icc T (2*T):=by dsimp only [s];constructor <;> linarith only [(geo e he).1,(geo e he).2.1,hab.1,hab.2]
    have active : a₀/2<A e t:=by have pos:0<a₀:=div_pos (Real.rpow_pos_of_pos vp _) (by norm_num);change a₀≤A e t at jump;linarith
    obtain ⟨⟨ll,uu⟩,os⟩:=wings e he t inside
    exact out t ht (fun h=>clean (Or.inl h)) e he hab i lab strip hit jump qtime ll uu os ((selected e he).2.2.2 t inside active).1 deep jet

end KS.Stability
