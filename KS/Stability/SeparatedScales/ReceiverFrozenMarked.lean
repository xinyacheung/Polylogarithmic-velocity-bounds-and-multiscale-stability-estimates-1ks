import KS.Stability.SeparatedScales.ReceiverNonweakMarkedRegistered
import KS.Stability.SeparatedScales.ReceiverFrozenSixth
import KS.Stability.Ritz.ModeLedgerFrozenReference
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
local notation "κ₀" => (1/10000000000:ℝ)
local notation "α₀" => (3/10000000000:ℝ)
local notation "c₀" => (7/10000000000:ℝ)
local notation "d₀" => (2/1000000:ℝ)

def SeparatedFrozenMarkedEstimate (D s q Afit Γ : ℝ) (Φ : ℝ→ℝ) : Prop :=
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
    ∀ Rpos : 0<R,∀ (i : ℤ) (lab mark ξ m k δ E : ℝ),
    (∀ x∈I,|x-lab|≤3*W) →
    (∃ x∈I,macroFlankLatticeHat R i x≠0 ∧ |x-mark|≤h*M ∧ ¬receiverWeakFlankPoint φ hφ c₀ d₀ M t x) →
    |ξ-mark|≤rad → 0<k → k^3≤M → 0≤δ → δ≤Afit*M^(-q) →
    E/k^3≤Afit*M^(-q) →
    |physicalTwoFlankCenter φ hφ R Rpos t ξ-m|≤E →
    |physicalTwoFlankHalfJump φ hφ R Rpos t ξ-k^3|≤E →
    let a₁:=ξ-H/k
    let a₂:=ξ+H/k
    let l:=min ((i:ℝ)*R-2*R) a₁
    let u:=max ((i:ℝ)*R+2*R) a₂
    let y:=fun x=>k*(x-ξ)
    (∀ x∈Icc a₁ a₂,|(U x-m)/k^3-Φ (y x)|≤δ ∧ ∀ (i:ℕ),1 ≤ i → i ≤ 4 →
      |iteratedDeriv i U x/(k^3*k^i)-iteratedDeriv i Φ (y x)|≤δ) →
    let ℓ:=M^(-1/3+s)
    ∀ pre post : ℝ,pre≤l → u+ℓ≤post → ∀ ψ : ℝ→ℝ,ContDiff ℝ 2 ψ →
    (∀ x,x∈Icc l a₁ ∨ x∈Icc a₂ u → ∀ y∈Ioo x (x+ℓ),ψ y=1) →
    (∫ y in pre..post,(deriv (deriv (ψ*(U-(fun z=>m+k^3*Φ (k*(z-ξ)))))) y)^2)≤(k^3)^3*M^(-30*s) →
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
theorem separated_scale_receiver_frozen_marked_of_reference {Φ : ℝ→ℝ} {Ct : ℝ} (F : RitzModeLedger.FrozenReference Φ Ct)
    {D s q Afit Γ : ℝ} (D1 : 1≤D) (budget : 4+κ₀<D*(κ₀/2000))
    (sp : 0<s) (ss : s≤1/3) (gain : 7*c₀/3≤s) (qp : 0<q) (qr : q<d₀-4*c₀/3)
    (ap : 0≤Afit) (gp : 1≤Γ) :
    SeparatedFrozenMarkedEstimate D s q Afit Γ Φ := by
  have jets (x : ℝ) (i : ℕ) (i1 : 1 ≤ i) (i4 : i ≤ 4) :
      |iteratedDeriv i Φ x|≤100*Real.exp (-(|x|/3)):=by
    convert F.jets x i i1 i4 using 2; congr 1; ring
  have sixth:=separated_scale_receiver_frozen_sixth Φ F.regular F.wave F.amplitude jets
  have fit (x : ℝ) : |Φ x|≤30124 ∧ |iteratedDeriv 6 Φ x|≤30124:=
    ⟨(F.amplitude x).trans (by norm_num),(sixth x).2.2⟩
  have tails (x : ℝ) (i : ℕ) (i1 : 1 ≤ i) (i4 : i ≤ 4) :
      |iteratedDeriv i Φ x|≤30124*Real.exp (-(1/3:ℝ)*|x|):=
    (F.jets x i i1 i4).trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le)
  have qk : q≤2*(1-c₀)/3:=by norm_num at qr ⊢;linarith only [qr]
  obtain ⟨ε,ep,sm,floor,f1,S⟩:=separated_scale_receiver_nonweak_marked_registered
    (decay:=1/3) (ℒ:=1) (μ:=1/1200000) (by norm_num) F.nonneg (by norm_num : 0<κ₀) (by norm_num) D1 budget
    (by norm_num : 0<α₀) (by norm_num) (by norm_num) (by norm_num : α₀+2*κ₀<4*c₀/3)
    (by norm_num : α₀+2*κ₀+4*c₀<d₀) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    sp ss gain qp qr qk (by norm_num) (by norm_num;linarith only [ss]) (by norm_num : (1:ℝ)≤30124) ap (by norm_num) gp
  refine ⟨ε,ep,sm,floor,f1,?_⟩
  intro φ hφ V₀ n amps M V1 high w t ht j base width I U K h T W rad R H Rpos i lab mark ξ m k δ E strip hot near kp ku δ0 δfit Efit mc ac a₁ a₂ l u y core ℓ pre post pl up ψ cψ flat curvature deep p dp z jet χ wt b slope mat Q col X
  have vp:=zero_le_one.trans (f1.trans high)
  have ez : |(0:ℝ)|≤Afit*M^(-q):=by rw [abs_zero];exact mul_nonneg ap (Real.rpow_nonneg vp _)
  have O (y : ℝ) : iteratedDeriv 4 Φ y+(0:ℝ)*iteratedDeriv 2 Φ y+Φ y*deriv Φ y=0:=by simpa only [zero_mul,add_zero] using F.wave y
  have result:=S V₀ n V1 high w t ht Rpos i lab mark ξ m k δ E 0 strip hot near kp ku δ0 δfit Efit ez mc ac Φ F.regular fit tails O
    F.weight_continuous F.bend_continuous F.potential_continuous (fun x _=>F.tail x) F.margin
  exact result core pre post pl up ψ cψ flat curvature deep jet


theorem separated_scale_receiver_frozen_marked
    {D s q Afit Γ : ℝ} (D1 : 1≤D) (budget : 4+κ₀<D*(κ₀/2000))
    (sp : 0<s) (ss : s≤1/3) (gain : 7*c₀/3≤s) (qp : 0<q) (qr : q<d₀-4*c₀/3)
    (ap : 0≤Afit) (gp : 1≤Γ) :
    ∃ (Φ : ℝ→ℝ) (Ct : ℝ),RitzModeLedger.FrozenReference Φ Ct ∧ SeparatedFrozenMarkedEstimate D s q Afit Γ Φ := by
  obtain ⟨Φ,Ct,F⟩:=RitzModeLedger.frozen_reference
  exact ⟨Φ,Ct,F,separated_scale_receiver_frozen_marked_of_reference F D1 budget sp ss gain qp qr ap gp⟩

end KS.Stability
