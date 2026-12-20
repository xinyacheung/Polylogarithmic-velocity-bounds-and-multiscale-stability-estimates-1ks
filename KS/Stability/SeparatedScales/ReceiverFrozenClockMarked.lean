import KS.Stability.SeparatedScales.ReceiverFrozenMarked
import KS.Stability.SeparatedScales.ReceiverLongTrueWings
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
local notation "κ₀" => (1/10000000000:ℝ)
local notation "α₀" => (3/10000000000:ℝ)
local notation "c₀" => (7/10000000000:ℝ)
local notation "d₀" => (2/1000000:ℝ)

def SeparatedFrozenClockMarkedEstimate (D s q Afit Γ σ : ℝ) (Φ : ℝ→ℝ) : Prop :=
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
    ∀ Rpos : 0<R,∀ (i : ℤ) (lab mark ξ m k δ : ℝ),
    (∀ x∈I,|x-lab|≤3*W) →
    (∃ x∈I,macroFlankLatticeHat R i x≠0 ∧ |x-mark|≤h*M ∧ ¬receiverWeakFlankPoint φ hφ c₀ d₀ M t x) →
    |ξ-mark|≤rad → 0<k → M^(1-(1/1000000:ℝ))/16≤k^3 → k^3≤M → 0≤δ → δ≤Afit*M^(-q) →
    let a₁:=ξ-H/k
    let a₂:=ξ+H/k
    let l:=min ((i:ℝ)*R-2*R) a₁
    let u:=max ((i:ℝ)*R+2*R) a₂
    let y:=fun x=>k*(x-ξ)
    (∀ x∈Icc a₁ a₂,|(U x-m)/k^3-Φ (y x)|≤δ ∧ ∀ (i:ℕ),1 ≤ i → i ≤ 4 →
      |iteratedDeriv i U x/(k^3*k^i)-iteratedDeriv i Φ (y x)|≤δ) →
    let ℓ:=M^(-1/3+s)
    let L:=M^(5/1000000:ℝ)
    ∀ pre post : ℝ,pre≤l → u+ℓ≤post → pre≤ξ-L/k → ξ+L/k≤post → ∀ ψ : ℝ→ℝ,ContDiff ℝ 2 ψ →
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

/-- The reference, spectrum, complete shoulder estimates and all
ancestral energy costs are discharged on the physical lattice. The
remaining inputs concern only the actual solution's marked fit and
its measured clock. -/
theorem separated_scale_receiver_frozen_clock_marked_of_reference {Φ : ℝ→ℝ} {Ct : ℝ} (F : RitzModeLedger.FrozenReference Φ Ct)
    {D s q Afit Γ σ : ℝ} (D1 : 1≤D) (budget : 4+κ₀<D*(κ₀/2000))
    (sp : 0<s) (ss : s≤1/3) (gain : 7*c₀/3≤s) (qp : 0<q) (qr : q<d₀-4*c₀/3)
    (qs : q≤1/1000000) (σp : (1/1000000:ℝ)≤σ) (order : s≤σ) (ap : 0≤Afit) (gp : 1≤Γ) :
    SeparatedFrozenClockMarkedEstimate D s q Afit Γ σ Φ := by
  obtain ⟨Bw,bp,wing⟩:=separated_scale_receiver_long_true_wings (g:=1/1000000) (b:=5/1000000)
    (d:=d₀) (s:=σ) (by norm_num) qp (by norm_num) (by norm_num) (by norm_num)
    (by norm_num;linarith only [qs]) (by norm_num;linarith only [qs,σp]) ap (by norm_num : (0:ℝ)≤31/25)
  let A:=max Afit Bw
  have a0:=ap.trans (le_max_left Afit Bw)
  obtain ⟨ε,ep,em,floor,f1,S⟩:=separated_scale_receiver_frozen_marked_of_reference F D1 budget sp ss gain qp qr a0 gp
  obtain ⟨mW,Wcap⟩:=eventually_atTop.1 wing
  obtain ⟨mP,powers⟩:=eventually_atTop.1 separated_scale_receiver_powers
  refine ⟨ε,ep,em,max floor (max mW mP),f1.trans (le_max_left ..),?_⟩
  intro φ hφ V₀ n amps M V1 high w t ht j base width I U K h T W rad R H Rpos i lab mark ξ m k δ strip active near kp macroAmp ku δ0 δfit a₁ a₂ l u y core ℓ L pre post pl up anchorL anchorR ψ cψ plateau flat curvature deep p dp z jet χ wt b slope mat Q col X
  have hi:=(le_max_left ..).trans high
  have hW:=(le_max_right ..).trans high
  have hm:=f1.trans hi
  have vp:=zero_lt_one.trans_le hm
  obtain ⟨x₀,xI,hit,close,hot⟩:=active
  let last:=Fin.last n
  have htime:=w.time last (mem_Icc_of_Ioo ht)
  have hspace:=w.space last t (mem_Icc_of_Ioo ht) x₀ xI
  have pwr:=powers M ((le_max_right ..).trans hW)
  have h1 : h≤1/16:=pwr.2.2.1
  have b1 : h*M^((1/2:ℝ)/6000)≤1/16:=pwr.2.2.2.2.2.2.1
  have r1 : rad≤M/16:=by
    have H:=mul_le_mul_of_nonneg_right b1 vp.le;dsimp only [rad];nlinarith only [H]
  have loc : |ξ-x₀|≤M^D*M:=by
    have tr:=abs_sub_le ξ mark x₀
    rw [abs_sub_comm mark x₀] at tr
    have hmp:=mul_le_mul_of_nonneg_right h1 vp.le
    have MM : M≤M^D*M:=le_mul_of_one_le_left vp.le (Real.one_le_rpow hm (zero_le_one.trans D1))
    linarith only [tr,near,r1,close,hmp,MM,vp]
  have Hp : 0≤H:=by dsimp only [H];simpa only [one_mul] using Real.log_nonneg hm
  have zz : ξ∈Icc a₁ a₂:=by
    have v:=div_nonneg Hp kp.le
    exact ⟨by dsimp only [a₁];linarith only [v],by dsimp only [a₂];linarith only [v]⟩
  have center : |(U ξ-m)/k^3-Φ 0|≤Afit*M^(-q):=by simpa only [y,sub_self,mul_zero] using ((core ξ zz).1.trans δfit)
  have Rform : (fun x=>U x-m-k^3*Φ (k*(x-ξ)))=U-(fun x=>m+k^3*Φ (k*(x-ξ))):=by funext x;change _=U x-(m+_);ring
  obtain ⟨mc,ac⟩:=Wcap M ((le_max_left ..).trans hW) (w.history last) (zero_le_one.trans D1) htime hspace loc kp macroAmp ku Rpos Φ ψ (F.regular.of_le (by norm_num)) cψ F.amplitude F.far center anchorL anchorR plateau (by rwa [Rform])
  let E:=k^3*(Bw*M^(-q))
  have mass : E/k^3≤A*M^(-q):=by dsimp only [E];rw [mul_div_cancel_left₀ _ (pow_pos kp 3).ne'];exact mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg vp.le _)
  have δ' := δfit.trans (mul_le_mul_of_nonneg_right (le_max_left Afit Bw) (Real.rpow_nonneg vp.le (-q)))
  have cmp:=Real.rpow_le_rpow_of_exponent_le hm (by linarith only [order] : -30*σ≤ -30*s)
  exact S V₀ n V1 hi w t ht Rpos i lab mark ξ m k δ E strip ⟨x₀,xI,hit,close,hot⟩ near kp ku δ0 δ' mass mc ac core pre post pl up ψ cψ flat (curvature.trans (mul_le_mul_of_nonneg_left cmp (pow_nonneg (pow_nonneg kp.le 3) 3))) deep jet


theorem separated_scale_receiver_frozen_clock_marked
    {D s q Afit Γ σ : ℝ} (D1 : 1≤D) (budget : 4+κ₀<D*(κ₀/2000))
    (sp : 0<s) (ss : s≤1/3) (gain : 7*c₀/3≤s) (qp : 0<q) (qr : q<d₀-4*c₀/3)
    (qs : q≤1/1000000) (σp : (1/1000000:ℝ)≤σ) (order : s≤σ) (ap : 0≤Afit) (gp : 1≤Γ) :
    ∃ (Φ : ℝ→ℝ) (Ct : ℝ),RitzModeLedger.FrozenReference Φ Ct ∧ SeparatedFrozenClockMarkedEstimate D s q Afit Γ σ Φ := by
  obtain ⟨Φ,Ct,F⟩:=RitzModeLedger.frozen_reference
  exact ⟨Φ,Ct,F,separated_scale_receiver_frozen_clock_marked_of_reference F D1 budget sp ss gain qp qr qs σp order ap gp⟩

end KS.Stability
