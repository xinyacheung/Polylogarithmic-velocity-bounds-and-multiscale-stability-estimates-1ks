import KS.Stability.SeparatedScales.ReceiverSquareMarked
import KS.Stability.SeparatedScales.ReceiverFrozenMinimizer
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
local notation "κ₀" => (1/10000000000:ℝ)
local notation "α₀" => (3/10000000000:ℝ)
local notation "c₀" => (7/10000000000:ℝ)
local notation "d₀" => (2/1000000:ℝ)

def SeparatedRegisteredSquareEstimate (D _s _q Γ σ : ℝ) (η : ℝ→ℝ) (J : ℝ) (Φ : ℝ→ℝ) : Prop :=
    ∃ ε : ℝ,0<ε ∧ 4*ε≤1/4 ∧ ∃ stop : ℝ,1≤stop ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (V₀ : ℝ) (n : ℕ),let amps:=scaleAmplitude V₀ (κ₀/2000)
    let M:=amps n
    1≤V₀ → stop≤M → ∀ w : JointWallPhysicalReceiverWindow φ hφ amps n D α₀,
    ∀ t∈Ioo w.a w.b,let j:=fun i=>(w.history i).layer
    let base:=w.L t
    let width:=w.D t
    let I:=Icc base (base+width)
    let U:=physicalKSHeightSlope φ hφ t
    let K:=M^(1-c₀)
    let h:=(M^(-(1/3:ℝ)))^4*M^(3/4:ℝ)
    let T:=h*M^((1/2:ℝ)/3000)
    let W:=4096*Γ*(M*T)
    let rad:=h*M*M^((1/2:ℝ)/6000)
    let R:=M^(-1/3+d₀)
    let _H:=1*Real.log M
    ∀ Rpos : 0<R,∀ (i : ℤ) (lab mark : ℝ) (rp : 0<rad),
    (∀ x∈I,|x-lab|≤3*W) →
    (∃ x∈I,macroFlankLatticeHat R i x≠0 ∧ |x-mark|≤h*M ∧ ¬receiverWeakFlankPoint φ hφ c₀ d₀ M t x) →
    let m:=physicalTwoFlankCenter φ hφ rad rp t mark
    let a:=physicalTwoFlankHalfJump φ hφ rad rp t mark
    let k:=a^(1/3:ℝ)
    M^(1-(1/1000000:ℝ))/16≤a →
    localizedPhysicalFlankFit φ hφ t mark rad rp 7 J 36 →
    let ψ:=fun x=>η ((x-mark)/rad)
    let obj:=fun Y=>∫ x,(ψ x)^2*(U x-m-a*Φ (k*(x-Y)))^2
    (∃ ξ,∀ Y,obj ξ≤obj Y) ∧ ∀ ξ,(∀ Y,obj ξ≤obj Y) → ∀ pre post : ℝ,
    pre≤mark-rad → mark+rad≤post →
    (∫ y in pre..post,(deriv (deriv (ψ*(U-(fun z=>m+k^3*Φ (k*(z-ξ)))))) y)^2)≤(k^3)^3*M^(-30*σ) →
    (∀ x∈Ioo base (base+width),(j (Fin.last n)).age*M^(2-κ₀)/2≤(j (Fin.last n)).bareObservation 0 0 t x) →
    ∀ {p dp z : CellL2},CellZeroTraceJet p dp z →
    let χ:=macroFlankLatticeHat R i
    let wt:=physicalTwoFlankWeight φ hφ R Rpos K (31/25) (5/4)
    let b:=fun x=> -(Real.log (wt t x))/2
    let S:=fun x=>deriv (fun y=>∑ i,(j i).observe 0 0 y t) x+deriv b x
    let mat:=fun x=>(deriv (fun s=>wt s x) t+U x*deriv (wt t) x)/(2*wt t x)
    let Q:=fun x=>physicalFiniteSignedWeakPressure j 0 0 (t,x)+mat x
    let col:=fun x=>Real.exp ((∑ i,(j i).observe 0 0 x t)+b x)*((Real.sqrt width)⁻¹*jetRep z ((x-base)/width))
    let X:=fun x=>χ x*col x
    macroFlankForm S Q X+4*ε*(∫ x,(deriv (deriv X) x)^2)≤ -(M^(4/3-α₀-2*κ₀)/512)*(∫ x,(X x)^2)

/-- The good-time strong patch: the same minimizing phase, a true macro flank sample,
and one physical curvature clock supply the full signed energy of the registered grid cell. -/
theorem separated_scale_receiver_registered_square_of_reference {Φ : ℝ→ℝ} {Ct : ℝ} (F : RitzModeLedger.FrozenReference Φ Ct)
    {D s q Γ σ θ : ℝ} (D1 : 1≤D) (budget : 4+κ₀<D*(κ₀/2000))
    (sp : 0<s) (ss : s≤1/3) (gain : 7*c₀/3≤s) (qp : 0<q) (qr : q<d₀-4*c₀/3)
    (qs : q≤1/1000000) (σp : (1/1000000:ℝ)≤σ) (order : s≤σ) (th : 0<θ) (qt : q<3*θ) (loss : (1/1000000:ℝ)≤3*θ) (extent : 6*θ≤5/1000000) (good : 3*θ≤σ) (gp : 1≤Γ) :
    ∃ (η : ℝ→ℝ) (J : ℝ),η=(hLUnitBump:ℝ→ℝ) ∧ 0≤J ∧ ContDiff ℝ (⊤ : ℕ∞) η ∧ (∀ x,η x∈Icc (0:ℝ) 1) ∧ (∀ x,|x|≤1 → η x=1) ∧ (∀ x,2< |x| → η x=0) ∧
    SeparatedRegisteredSquareEstimate D s q Γ σ η J Φ := by
  obtain ⟨η,J,unit,J0,cη,range,flat,outside,register⟩:=separated_scale_receiver_frozen_minimizer
  obtain ⟨ε,ep,em,floor,f1,S⟩:=separated_scale_receiver_square_marked_of_reference F D1 budget sp ss gain qp qr qs σp order th qt loss extent good gp
  obtain ⟨mP,powers⟩:=eventually_atTop.1 (separated_scale_receiver_phase_plateau_scale ss (zero_le_one.trans D1))
  refine ⟨η,J,unit,J0,cη,range,flat,outside,ε,ep,em,max floor mP,f1.trans (le_max_left ..),?_⟩
  intro φ hφ V₀ n amps M V1 high w t ht j base width I U K h T W rad R H Rpos i lab mark rp strip active m a k macroAmp fit ψ obj
  have hi:=(le_max_left ..).trans high
  have hm:=f1.trans hi
  have vp:=zero_lt_one.trans_le hm
  obtain ⟨r8,room,_⟩:=powers M ((le_max_right ..).trans high)
  have ap : 0<a:=(div_pos (Real.rpow_pos_of_pos vp _) (by norm_num : (0:ℝ)<16)).trans_le macroAmp
  have kp : 0<k:=Real.rpow_pos_of_pos ap _
  have eq : k^3=a:=by
    dsimp only [k];rw [←Real.rpow_natCast _ 3,←Real.rpow_mul ap.le];norm_num
  change 4*rad≤M^D*M at room
  have rbound : rad≤M^D*M:=by linarith only [room,rp]
  obtain ⟨best,where'⟩:=register F rp fit
  refine ⟨best,?_⟩
  intro ξ min pre post pl pu curvature deep p dp z jet χ wt b slope mat Q col X
  have near:=where' ξ min
  have min' : ∀ Y,(∫ x,(ψ x)^2*(U x-m-k^3*Φ (k*(x-ξ)))^2)≤∫ x,(ψ x)^2*(U x-m-k^3*Φ (k*(x-Y)))^2:=by
    rw [eq];exact min
  exact S V₀ n V1 hi w t ht Rpos i lab mark ξ k rad rp strip active near rbound kp (eq.symm ▸ macroAmp) eq.symm η (cη.of_le (by norm_cast)) range flat outside min' pre post pl pu curvature deep jet


theorem separated_scale_receiver_registered_square
    {D s q Γ σ θ : ℝ} (D1 : 1≤D) (budget : 4+κ₀<D*(κ₀/2000))
    (sp : 0<s) (ss : s≤1/3) (gain : 7*c₀/3≤s) (qp : 0<q) (qr : q<d₀-4*c₀/3)
    (qs : q≤1/1000000) (σp : (1/1000000:ℝ)≤σ) (order : s≤σ) (th : 0<θ) (qt : q<3*θ) (loss : (1/1000000:ℝ)≤3*θ) (extent : 6*θ≤5/1000000) (good : 3*θ≤σ) (gp : 1≤Γ) :
    ∃ (η : ℝ→ℝ) (J : ℝ),η=(hLUnitBump:ℝ→ℝ) ∧ 0≤J ∧ ContDiff ℝ (⊤ : ℕ∞) η ∧ (∀ x,η x∈Icc (0:ℝ) 1) ∧ (∀ x,|x|≤1 → η x=1) ∧ (∀ x,2< |x| → η x=0) ∧
    ∃ (Φ : ℝ→ℝ) (Ct : ℝ),RitzModeLedger.FrozenReference Φ Ct ∧ SeparatedRegisteredSquareEstimate D s q Γ σ η J Φ := by
  obtain ⟨Φ,Ct,F⟩:=RitzModeLedger.frozen_reference
  obtain ⟨η,J,unit,j0,regular,range,flat,outside,estimate⟩:=separated_scale_receiver_registered_square_of_reference F D1 budget sp ss gain qp qr qs σp order th qt loss extent good gp
  exact ⟨η,J,unit,j0,regular,range,flat,outside,Φ,Ct,F,estimate⟩

end KS.Stability
