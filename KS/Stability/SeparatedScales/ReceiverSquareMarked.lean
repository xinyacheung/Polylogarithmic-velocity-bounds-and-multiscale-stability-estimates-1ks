import KS.Stability.SeparatedScales.ReceiverNativeMarked
import KS.Stability.SeparatedScales.ReceiverPhasePlateauScale
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
local notation "κ₀" => (1/10000000000:ℝ)
local notation "α₀" => (3/10000000000:ℝ)
local notation "c₀" => (7/10000000000:ℝ)
local notation "d₀" => (2/1000000:ℝ)

def SeparatedSquareMarkedEstimate (D _s _q Γ σ : ℝ) (Φ : ℝ→ℝ) : Prop :=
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
    ∀ Rpos : 0<R,∀ (i : ℤ) (lab mark ξ k rMacro : ℝ) (rp : 0<rMacro),
    (∀ x∈I,|x-lab|≤3*W) →
    (∃ x∈I,macroFlankLatticeHat R i x≠0 ∧ |x-mark|≤h*M ∧ ¬receiverWeakFlankPoint φ hφ c₀ d₀ M t x) →
    |ξ-mark|≤rad/2 → rMacro≤M^D*M → 0<k → M^(1-(1/1000000:ℝ))/16≤k^3 →
    let m:=physicalTwoFlankCenter φ hφ rMacro rp t mark
    physicalTwoFlankHalfJump φ hφ rMacro rp t mark=k^3 →
    ∀ η : ℝ→ℝ,ContDiff ℝ 2 η → (∀ z,η z∈Icc (0:ℝ) 1) →
    (∀ z,|z|≤1 → η z=1) → (∀ z,2< |z| → η z=0) →
    let ψ:=fun x=>η ((x-mark)/rad)
    let obj:=fun Y=>∫ x,(ψ x)^2*(U x-m-k^3*Φ (k*(x-Y)))^2
    (∀ Y,obj ξ≤obj Y) → ∀ pre post : ℝ,pre≤mark-rad → mark+rad≤post →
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
theorem separated_scale_receiver_square_marked_of_reference {Φ : ℝ→ℝ} {Ct : ℝ} (F : RitzModeLedger.FrozenReference Φ Ct)
    {D s q Γ σ θ : ℝ} (D1 : 1≤D) (budget : 4+κ₀<D*(κ₀/2000))
    (sp : 0<s) (ss : s≤1/3) (gain : 7*c₀/3≤s) (qp : 0<q) (qr : q<d₀-4*c₀/3)
    (qs : q≤1/1000000) (σp : (1/1000000:ℝ)≤σ) (order : s≤σ) (th : 0<θ) (qt : q<3*θ) (loss : (1/1000000:ℝ)≤3*θ) (extent : 6*θ≤5/1000000) (good : 3*θ≤σ) (gp : 1≤Γ) :
    SeparatedSquareMarkedEstimate D s q Γ σ Φ := by
  obtain ⟨ε,ep,em,floor,f1,S⟩:=separated_scale_receiver_native_marked_of_reference F D1 budget sp ss gain qp qr qs σp order th qt loss extent good gp
  obtain ⟨mP,powers⟩:=eventually_atTop.1 (separated_scale_receiver_phase_plateau_scale ss (zero_le_one.trans D1))
  refine ⟨ε,ep,em,max floor mP,f1.trans (le_max_left ..),?_⟩
  intro φ hφ V₀ n amps M V1 high w t ht j base width I U K h T W rad R H Rpos i lab mark ξ k rMacro rp strip active near rbound kp macroAmp m eq η cη range flat outside ψ obj best pre post pl pu curvature deep p dp z jet χ wt b slope mat Q col X
  have hi:=(le_max_left ..).trans high
  have hm:=f1.trans hi
  have vp:=zero_lt_one.trans_le hm
  obtain ⟨x₀,xI,hit,close,hot⟩:=active
  obtain ⟨r8,room,obs,R1,ell,sc⟩:=powers M ((le_max_right ..).trans high)
  change 8≤rad at r8
  change 4*rad≤M^D*M at room
  change h*M≤rad/2 at obs
  have rpos : 0<rad:=by linarith only [r8]
  have den := rpos
  let parent:=w.history (Fin.last n)
  have htime:=w.time (Fin.last n) (mem_Icc_of_Ioo ht)
  have hspace:=w.space (Fin.last n) t (mem_Icc_of_Ioo ht) x₀ xI
  have mloc : |mark-x₀|≤M^D*M:=by rw [abs_sub_comm];linarith only [close,obs,room,rpos]
  have bound:=separated_scale_receiver_macro_anchor_cap parent htime hspace hm (zero_le_one.trans D1) rp mloc rbound
  rw [eq,abs_of_pos (pow_pos kp 3)] at bound
  change |m-parent.layer.speed|+k^3≤M at bound
  have ku : k^3≤M:=by linarith only [bound,abs_nonneg (m-parent.layer.speed)]
  obtain ⟨Hs,Ls⟩:=sc k kp macroAmp ku
  have cψ : ContDiff ℝ 2 ψ:=cη.comp ((contDiff_id.sub contDiff_const).div_const _)
  have core (x:ℝ) (hx:|x-mark|≤rad) : ψ x=1:=flat _ (by rw [abs_div,abs_of_pos den,div_le_one den];exact hx)
  have zero (x:ℝ) (hx:2*rad< |x-mark|) : ψ x=0:=outside _ (by
    rw [abs_div,abs_of_pos den,lt_div_iff₀ den];linarith only [hx])
  let χfit:=fun x=>(ψ x)^2
  have cχ : Continuous χfit:=cψ.continuous.pow 2
  have compact : HasCompactSupport χfit:=exists_compact_iff_hasCompactSupport.mp ⟨Icc (mark-2*rad) (mark+2*rad),isCompact_Icc,fun x hx=>by
    have d:2*rad< |x-mark|:=lt_of_not_ge (fun e=>hx ⟨by linarith only [(abs_le.mp e).1],by linarith only [(abs_le.mp e).2]⟩)
    simp only [χfit,zero x d,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]⟩
  have range' (x:ℝ) : χfit x∈Icc (0:ℝ) 1:=⟨sq_nonneg _,pow_le_one₀ (range _).1 (range _).2⟩
  have supp' (x:ℝ) (hx:χfit x≠0) : |x-mark|≤M^D*M:=by
    apply le_trans _ (show 2*rad≤M^D*M by linarith only [room,rpos])
    exact le_of_not_gt (fun e=>hx (by simp [χfit,zero x e]))
  have obs' : |x₀-(i:ℝ)*R|≤R:=((macro_flank_lattice_cutoff R Rpos i).2.2 x₀ hit).le
  have Hg : 0≤H:=by dsimp only [H];simpa only [one_mul] using Real.log_nonneg hm
  obtain ⟨ll,uu,lcal,ucal,cal,ccal,shoulder⟩:=separated_scale_receiver_phase_plateau Rpos kp r8 R1 Hg (by simpa only [H,one_mul] using Hs) Ls ell near (close.trans obs) obs' ψ core
  have within : |ξ-mark|≤rad:=by linarith only [near,rpos]
  exact S V₀ n V1 hi w t ht Rpos i lab mark ξ k rMacro rp strip ⟨x₀,xI,hit,close,hot⟩ within rbound kp macroAmp eq χfit cχ compact range' supp' ccal best pre post (pl.trans ll) (uu.trans pu) (pl.trans lcal) (ucal.trans pu) ψ cψ cal shoulder curvature deep jet


theorem separated_scale_receiver_square_marked
    {D s q Γ σ θ : ℝ} (D1 : 1≤D) (budget : 4+κ₀<D*(κ₀/2000))
    (sp : 0<s) (ss : s≤1/3) (gain : 7*c₀/3≤s) (qp : 0<q) (qr : q<d₀-4*c₀/3)
    (qs : q≤1/1000000) (σp : (1/1000000:ℝ)≤σ) (order : s≤σ) (th : 0<θ) (qt : q<3*θ) (loss : (1/1000000:ℝ)≤3*θ) (extent : 6*θ≤5/1000000) (good : 3*θ≤σ) (gp : 1≤Γ) :
    ∃ (Φ : ℝ→ℝ) (Ct : ℝ),RitzModeLedger.FrozenReference Φ Ct ∧ SeparatedSquareMarkedEstimate D s q Γ σ Φ := by
  obtain ⟨Φ,Ct,F⟩:=RitzModeLedger.frozen_reference
  exact ⟨Φ,Ct,F,separated_scale_receiver_square_marked_of_reference F D1 budget sp ss gain qp qr qs σp order th qt loss extent good gp⟩

end KS.Stability
