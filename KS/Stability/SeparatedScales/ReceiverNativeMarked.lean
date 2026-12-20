import KS.Stability.SeparatedScales.ReceiverFrozenClockMarked
import KS.Stability.SeparatedScales.ReceiverNativePhase
import KS.Stability.SeparatedScales.ReceiverMacroAnchorCap
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
local notation "κ₀" => (1/10000000000:ℝ)
local notation "α₀" => (3/10000000000:ℝ)
local notation "c₀" => (7/10000000000:ℝ)
local notation "d₀" => (2/1000000:ℝ)

def SeparatedNativeMarkedEstimate (D s _q Γ σ : ℝ) (Φ : ℝ→ℝ) : Prop :=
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
    let H:=1*Real.log M
    ∀ Rpos : 0<R,∀ (i : ℤ) (lab mark ξ k rMacro : ℝ) (rp : 0<rMacro),
    (∀ x∈I,|x-lab|≤3*W) →
    (∃ x∈I,macroFlankLatticeHat R i x≠0 ∧ |x-mark|≤h*M ∧ ¬receiverWeakFlankPoint φ hφ c₀ d₀ M t x) →
    |ξ-mark|≤rad → rMacro≤M^D*M → 0<k → M^(1-(1/1000000:ℝ))/16≤k^3 →
    let m:=physicalTwoFlankCenter φ hφ rMacro rp t mark
    physicalTwoFlankHalfJump φ hφ rMacro rp t mark=k^3 →
    let a₁:=ξ-H/k
    let a₂:=ξ+H/k
    let l:=min ((i:ℝ)*R-2*R) a₁
    let u:=max ((i:ℝ)*R+2*R) a₂
    let ℓ:=M^(-1/3+s)
    let L:=M^(5/1000000:ℝ)
    ∀ χfit : ℝ→ℝ,Continuous χfit → HasCompactSupport χfit → (∀ x,χfit x∈Icc (0:ℝ) 1) →
    (∀ x,χfit x≠0 → |x-mark|≤M^D*M) → (∀ z,|z|≤L → χfit (ξ+k⁻¹*z)=1) →
    let obj:=fun Y=>∫ x,χfit x*(U x-m-k^3*Φ (k*(x-Y)))^2
    (∀ Y,obj ξ≤obj Y) → ∀ pre post : ℝ,pre≤l → u+ℓ≤post → pre≤ξ-L/k → ξ+L/k≤post → ∀ ψ : ℝ→ℝ,ContDiff ℝ 2 ψ →
    (∀ x∈Ioo (ξ-L/k) (ξ+L/k),ψ x=1) →
    (∀ x,x∈Icc l a₁ ∨ x∈Icc a₂ u → ∀ y∈Ioo x (x+ℓ),ψ y=1) →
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
theorem separated_scale_receiver_native_marked_of_reference {Φ : ℝ→ℝ} {Ct : ℝ} (F : RitzModeLedger.FrozenReference Φ Ct)
    {D s q Γ σ θ : ℝ} (D1 : 1≤D) (budget : 4+κ₀<D*(κ₀/2000))
    (sp : 0<s) (ss : s≤1/3) (gain : 7*c₀/3≤s) (qp : 0<q) (qr : q<d₀-4*c₀/3)
    (qs : q≤1/1000000) (σp : (1/1000000:ℝ)≤σ) (order : s≤σ) (th : 0<θ) (qt : q<3*θ) (loss : (1/1000000:ℝ)≤3*θ) (extent : 6*θ≤5/1000000) (good : 3*θ≤σ) (gp : 1≤Γ) :
    SeparatedNativeMarkedEstimate D s q Γ σ Φ := by
  obtain ⟨Afit,ap,native⟩:=separated_scale_receiver_native_phase th qp qt loss extent good
  obtain ⟨ε,ep,em,floor,f1,S⟩:=separated_scale_receiver_frozen_clock_marked_of_reference F D1 budget sp ss gain qp qr qs σp order ap gp
  obtain ⟨mN,nat⟩:=eventually_atTop.1 native
  obtain ⟨mP,powers⟩:=eventually_atTop.1 separated_scale_receiver_powers
  refine ⟨ε,ep,em,max floor (max mN mP),f1.trans (le_max_left ..),?_⟩
  intro φ hφ V₀ n amps M V1 high w t ht j base width I U K h T W rad R H Rpos i lab mark ξ k rMacro rp strip active near rbound kp macroAmp m eq a₁ a₂ l u ℓ L χfit cχ compact range supp fflat obj best pre post pl up anchorL anchorR ψ cψ plateau flat curvature deep p dp z jet χ wt b slope mat Q col X
  have hi:=(le_max_left ..).trans high
  have hW:=(le_max_right ..).trans high
  have hm:=f1.trans hi
  have vp:=zero_lt_one.trans_le hm
  obtain ⟨x₀,xI,hit,close,hot⟩:=active
  let last:=Fin.last n
  let parent:=w.history last
  have htime:=w.time last (mem_Icc_of_Ioo ht)
  have hspace:=w.space last t (mem_Icc_of_Ioo ht) x₀ xI
  have pwr:=powers M ((le_max_right ..).trans hW)
  have h1 : h≤1/16:=pwr.2.2.1
  have b1 : h*M^((1/2:ℝ)/6000)≤1/16:=pwr.2.2.2.2.2.2.1
  have r1 : rad≤M/16:=by
    have H:=mul_le_mul_of_nonneg_right b1 vp.le;dsimp only [rad];nlinarith only [H]
  have hmp:=mul_le_mul_of_nonneg_right h1 vp.le
  have MM : M≤M^D*M:=le_mul_of_one_le_left vp.le (Real.one_le_rpow hm (zero_le_one.trans D1))
  have loc : |ξ-x₀|≤M^D*M:=by
    have tr:=abs_sub_le ξ mark x₀
    rw [abs_sub_comm mark x₀] at tr
    linarith only [tr,near,r1,close,hmp,MM,vp]
  have mloc : |mark-x₀|≤M^D*M:=by rw [abs_sub_comm];linarith only [close,hmp,MM,vp]
  have cap:=separated_scale_receiver_macro_anchor_cap parent htime hspace hm (zero_le_one.trans D1) rp mloc rbound
  rw [eq,abs_of_pos (pow_pos kp 3)] at cap
  change |m-parent.layer.speed|+k^3≤M at cap
  have mid : |m-parent.layer.speed|≤M:=by linarith only [cap,pow_nonneg kp.le 3]
  have ku : k^3≤M:=by linarith only [cap,abs_nonneg (m-parent.layer.speed)]
  have supp' (x:ℝ) (hx:χfit x≠0) : |x-x₀|≤4*(M^D)*M:=by
    nlinarith only [abs_sub_le x mark x₀,supp x hx,mloc,MM,vp]
  have Rform : (fun x=>U x-m-k^3*Φ (k*(x-ξ)))=U-(fun x=>m+k^3*Φ (k*(x-ξ))):=by funext x;change _=U x-(m+_);ring
  have core:=nat M ((le_max_left ..).trans hW) F parent (zero_le_one.trans D1) htime hspace loc mid kp macroAmp ku χfit ψ cχ compact range supp' cψ best fflat anchorL anchorR plateau (by rwa [Rform])
  let δ:=Afit*M^(-q)
  have δ0 : 0≤δ:=mul_nonneg ap (Real.rpow_nonneg vp.le _)
  exact S V₀ n V1 hi w t ht Rpos i lab mark ξ m k δ strip ⟨x₀,xI,hit,close,hot⟩ near kp macroAmp ku δ0 le_rfl (by simpa only [H,a₁,a₂,one_mul] using core) pre post pl up anchorL anchorR ψ cψ plateau flat curvature deep jet


theorem separated_scale_receiver_native_marked
    {D s q Γ σ θ : ℝ} (D1 : 1≤D) (budget : 4+κ₀<D*(κ₀/2000))
    (sp : 0<s) (ss : s≤1/3) (gain : 7*c₀/3≤s) (qp : 0<q) (qr : q<d₀-4*c₀/3)
    (qs : q≤1/1000000) (σp : (1/1000000:ℝ)≤σ) (order : s≤σ) (th : 0<θ) (qt : q<3*θ) (loss : (1/1000000:ℝ)≤3*θ) (extent : 6*θ≤5/1000000) (good : 3*θ≤σ) (gp : 1≤Γ) :
    ∃ (Φ : ℝ→ℝ) (Ct : ℝ),RitzModeLedger.FrozenReference Φ Ct ∧ SeparatedNativeMarkedEstimate D s q Γ σ Φ := by
  obtain ⟨Φ,Ct,F⟩:=RitzModeLedger.frozen_reference
  exact ⟨Φ,Ct,F,separated_scale_receiver_native_marked_of_reference F D1 budget sp ss gain qp qr qs σp order th qt loss extent good gp⟩

end KS.Stability
