import KS.Stability.SeparatedScales.ReceiverStrongMarkedRegistered
import KS.Stability.SeparatedScales.ReceiverStrongWitnessJump
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Direct physical strong-cell estimate. The two measured wings are read
once at the actual phase, and the same measured curvature pays all
shoulders. The cutoff and the full ancestral trajectory are the ones
used by the physical IMS grid. -/
theorem separated_scale_receiver_nonweak_marked_registered
    {decay Ct κ D α c d s q ℒ Bfit Afit μ Γ : ℝ} (om : 0<decay) (ct : 0≤Ct)
    (hk : 0<κ) (hk1 : κ≤1) (D1 : 1≤D) (budget : 4+κ<D*(κ/2000))
    (ha : 0<α) (hκ : 2*κ<α) (hEx : 0<4/3-α-2*κ)
    (wg : α+2*κ<4*c/3) (fg : α+2*κ+4*c<d) (hc : 0≤c) (c1 : c≤1) (d1 : d≤1/3)
    (loss : α+2*κ=3/10000000000+2/10000000000)
    (sp : 0<s) (ss : s≤1/3) (gain : 7*c/3≤s) (qp : 0<q) (qr : q<d-4*c/3)
    (qk : q≤2*(1-c)/3) (lp : 0<ℒ) (long : s/decay≤ℒ)
    (bp : 1≤Bfit) (ap : 0≤Afit) (np : 0<μ) (gp : 1≤Γ) :
    ∃ ε : ℝ,0<ε ∧ 4*ε≤1/4 ∧ ∃ stop : ℝ,1≤stop ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (V₀ : ℝ) (n : ℕ),let amps:=scaleAmplitude V₀ (κ/2000)
    let M:=amps n
    1≤V₀ → stop≤M → ∀ w : JointWallPhysicalReceiverWindow φ hφ amps n D α,
    ∀ t∈Ioo w.a w.b,let j:=fun i=>(w.history i).layer
    let base:=w.L t
    let width:=w.D t
    let I:=Icc base (base+width)
    let U:=physicalKSHeightSlope φ hφ t
    let K:=M^(1-c)
    let h:=(M^(-(1/3:ℝ)))^4*M^(3/4:ℝ)
    let T:=h*M^((1/2:ℝ)/3000)
    let W:=4096*Γ*(M*T)
    let rad:=h*M*M^((1/2:ℝ)/6000)
    let R:=M^(-1/3+d)
    let H:=ℒ*Real.log M
    ∀ Rpos : 0<R,∀ (i : ℤ) (lab mark ξ m k δ E εw : ℝ),
    (∀ x∈I,|x-lab|≤3*W) →
    (∃ x∈I,macroFlankLatticeHat R i x≠0 ∧ |x-mark|≤h*M ∧ ¬receiverWeakFlankPoint φ hφ c d M t x) →
    |ξ-mark|≤rad → 0<k → k^3≤M → 0≤δ → δ≤Afit*M^(-q) →
    E/k^3≤Afit*M^(-q) → |εw|≤Afit*M^(-q) →
    |physicalTwoFlankCenter φ hφ R Rpos t ξ-m|≤E →
    |physicalTwoFlankHalfJump φ hφ R Rpos t ξ-k^3|≤E →
    let a₁:=ξ-H/k
    let a₂:=ξ+H/k
    let l:=min ((i:ℝ)*R-2*R) a₁
    let u:=max ((i:ℝ)*R+2*R) a₂
    ∀ Φ : ℝ→ℝ,ContDiff ℝ 6 Φ →
    (∀ y, |Φ y|≤Bfit ∧ |iteratedDeriv 6 Φ y|≤Bfit) →
    (∀ y,∀ (i:ℕ),1 ≤ i → i ≤ 4 → |iteratedDeriv i Φ y|≤Bfit*Real.exp (-decay*|y|)) →
    (∀ y,iteratedDeriv 4 Φ y+εw*iteratedDeriv 2 Φ y+Φ y*deriv Φ y=0) →
    let ws:=fun z=>flankReferenceProfile (31/25) (5/4) (Φ z)
    let bs:=fun z=> -(2*iteratedDeriv 2 ws z)
    let vs:=fun z=>(iteratedDeriv 4 ws z+εw*iteratedDeriv 2 ws z-deriv (ws*Φ) z)/2
    Continuous ws → Continuous bs → Continuous vs →
    (∀ x,H≤|x| → |bs x|≤Ct*Real.exp (-decay*|x|) ∧ |vs x|≤Ct*Real.exp (-decay*|x|)) →
    (∀ (G : ℝ→ℝ),ContDiff ℝ 1 G → (∀ l u,AbsolutelyContinuousOnInterval (deriv G) l u) →
      Integrable (fun x=>(deriv (deriv G) x)^2) →
      μ*((G 0)^2+(deriv G 0)^2+(∫ x,(deriv (deriv G) x)^2))≤
        ∫ x,ws x*(deriv (deriv G) x)^2+bs x*(deriv G x)^2+vs x*(G x)^2) →
    let y:=fun x=>k*(x-ξ)
    (∀ x∈Icc a₁ a₂,|(U x-m)/k^3-Φ (y x)|≤δ ∧ ∀ (i:ℕ),1 ≤ i → i ≤ 4 →
      |iteratedDeriv i U x/(k^3*k^i)-iteratedDeriv i Φ (y x)|≤δ) →
    let ℓ:=M^(-1/3+s)
    ∀ pre post : ℝ,pre≤l → u+ℓ≤post → ∀ ψ : ℝ→ℝ,ContDiff ℝ 2 ψ →
    (∀ x,x∈Icc l a₁ ∨ x∈Icc a₂ u → ∀ y∈Ioo x (x+ℓ),ψ y=1) →
    (∫ y in pre..post,(deriv (deriv (ψ*(U-(fun z=>m+k^3*Φ (k*(z-ξ)))))) y)^2)≤(k^3)^3*M^(-30*s) →
    (∀ x∈Ioo base (base+width),(j (Fin.last n)).age*M^(2-κ)/2≤(j (Fin.last n)).bareObservation 0 0 t x) →
    ∀ {p dp z : CellL2},CellZeroTraceJet p dp z →
    let χ:=macroFlankLatticeHat R i
    let wt:=physicalTwoFlankWeight φ hφ R Rpos K (31/25) (5/4)
    let b:=fun x=> -(Real.log (wt t x))/2
    let S:=fun x=>deriv (fun y=>∑ i,(j i).observe 0 0 y t) x+deriv b x
    let mat:=fun x=>(deriv (fun s=>wt s x) t+U x*deriv (wt t) x)/(2*wt t x)
    let Q:=fun x=>physicalFiniteSignedWeakPressure j 0 0 (t,x)+mat x
    let col:=fun x=>Real.exp ((∑ i,(j i).observe 0 0 x t)+b x)*((Real.sqrt width)⁻¹*jetRep z ((x-base)/width))
    let X:=fun x=>χ x*col x
    macroFlankForm S Q X+4*ε*(∫ x,(deriv (deriv X) x)^2)≤ -(M^(4/3-α-2*κ)/512)*(∫ x,(X x)^2) := by
  obtain ⟨ε,ep,sm,floor,f1,use⟩:=separated_scale_receiver_strong_marked_registered om ct hk hk1 D1 budget ha hκ hEx wg fg hc c1 d1 loss sp ss gain qp qr qk lp long bp ap np gp
  have space : 4*c/3<d:=by linarith only [qr,qp]
  have time : c+(3/10000000000+2/10000000000:ℝ)<d:=by linarith only [fg,loss,hc]
  obtain ⟨mJ,jump⟩:=eventually_atTop.1 (separated_scale_receiver_strong_witness_jump hc c1 sp ss gain bp (loss ▸ wg) space time d1)
  obtain ⟨mP,powers⟩:=eventually_atTop.1 separated_scale_receiver_powers
  have Ap : 0<Afit+1:=by linarith only [ap]
  obtain ⟨mE,small⟩:=eventually_atTop.1 ((tendsto_rpow_neg_atTop qp).eventually_lt_const (inv_pos.mpr Ap))
  refine ⟨ε,ep,sm,max floor (max mJ (max mP mE)),f1.trans (le_max_left ..),?_⟩
  intro φ hφ V₀ n amps M V1 high w t ht j base width I U K h T W rad R H Rpos i lab mark ξ m k δ E εw strip active near kp ku δ0 δfit Efit eps mc ac a₁ a₂ l u Φ cΦ bounds tails ode ws bs vs cw cb cv tail gap y fit ℓ pre post pl up ψ cψ flat curvature deep p dp z jet χ wt b slope mat Q col X
  have hF:=(le_max_left ..).trans high
  have hm:=f1.trans hF
  have hJ0:=(le_max_right ..).trans high
  have hP0:=(le_max_right ..).trans hJ0
  have pwr:=powers M ((le_max_left ..).trans hP0)
  have vp:=zero_lt_one.trans_le hm
  have h1 : h≤1/16:=pwr.2.2.1
  have b1 : h*M^((1/2:ℝ)/6000)≤1/16:=pwr.2.2.2.2.2.2.1
  have r1 : rad≤M/16:=by
    have H:=mul_le_mul_of_nonneg_right b1 vp.le;dsimp only [rad];nlinarith only [H]
  have qpos:=Real.rpow_pos_of_pos vp (-q)
  have es : M^(-q)<1/(Afit+1):=by simpa only [one_div] using small M ((le_max_right ..).trans hP0)
  have δ1 : δ≤1:=by linarith only [δfit,(lt_div_iff₀ Ap).mp es,qpos]
  have corePos : 0≤H:=mul_nonneg lp.le (Real.log_nonneg hm)
  have zz : ξ∈Icc a₁ a₂:=by
    have v:=div_nonneg corePos kp.le
    exact ⟨by dsimp only [a₁];linarith only [v],by dsimp only [a₂];linarith only [v]⟩
  obtain ⟨x₀,xI,hit,close,hot⟩:=active
  let last:=Fin.last n
  have htime:=w.time last (mem_Icc_of_Ioo ht)
  have hspace:=w.space last t (mem_Icc_of_Ioo ht) x₀ xI
  have loc : |ξ-x₀|≤M^D*M:=by
    have tr:=abs_sub_le ξ mark x₀
    rw [abs_sub_comm mark x₀] at tr
    have hmp:=mul_le_mul_of_nonneg_right h1 vp.le
    have MM : M≤M^D*M:=le_mul_of_one_le_left vp.le (Real.one_le_rpow hm (zero_le_one.trans D1))
    linarith only [tr,near,r1,close,hmp,MM,vp]
  have coreI (x : ℝ) : |k*(x-ξ)|≤H ↔ x∈Icc a₁ a₂:=by
    rw [abs_le]
    constructor
    · intro h
      have lo : -(H/k)≤x-ξ:=by rw [←neg_div];exact (div_le_iff₀ kp).mpr (by nlinarith only [h.1])
      have hi : x-ξ≤H/k:=(le_div_iff₀ kp).mpr (by nlinarith only [h.2])
      exact ⟨by dsimp only [a₁];linarith only [lo],by dsimp only [a₂];linarith only [hi]⟩
    · intro h
      have lo : -H/k≤x-ξ:=by rw [neg_div];have q : ξ-H/k≤x:=h.1;linarith only [q]
      have hi : x-ξ≤H/k:=by have q : x≤ξ+H/k:=h.2;linarith only [q]
      constructor <;> nlinarith only [(div_le_iff₀ kp).mp lo,(le_div_iff₀ kp).mp hi]
  have phase : (s/decay)*Real.log M≤H:=mul_le_mul_of_nonneg_right long (Real.log_nonneg hm)
  have gapHot : 3*K<k^3:=by
    apply jump M ((le_max_left ..).trans hJ0) (w.history last) (zero_le_one.trans D1) htime hspace hot loc kp ku om phase Φ ψ cΦ cψ bounds tails
    · simpa only [y,sub_self,mul_zero] using ((fit ξ zz).1.trans δ1)
    · intro inside j i1 i4
      exact ((fit x₀ ((coreI x₀).mp inside)).2 j i1 i4).trans δ1
    · intro far
      have notIn : x₀∉Icc a₁ a₂:=fun h=>far.not_ge ((coreI x₀).mpr h)
      have cap:=abs_lt.mp ((macro_flank_lattice_cutoff R Rpos i).2.2 x₀ hit)
      have ix : x₀∈Icc l u:=⟨(min_le_left ..).trans (by linarith only [cap.1,Rpos]),(show x₀≤(i:ℝ)*R+2*R by linarith only [cap.2,Rpos]).trans (le_max_left ..)⟩
      have shoulder : x₀∈Icc l a₁ ∨ x₀∈Icc a₂ u:=by
        rcases lt_or_ge x₀ a₁ with hl|hr
        · exact Or.inl ⟨ix.1,hl.le⟩
        · exact Or.inr ⟨le_of_not_ge (fun hu=>notIn ⟨hr,hu⟩),ix.2⟩
      exact ⟨pl.trans ix.1,(add_le_add ix.2 (le_refl ℓ)).trans up,flat x₀ shoulder,curvature⟩
  exact use V₀ n V1 hF w t ht Rpos i lab mark ξ m k δ E εw strip ⟨x₀,xI,hit,close⟩ near kp gapHot ku δ0 δfit Efit eps mc ac Φ cΦ bounds tails ode cw cb cv tail gap fit pre post pl up ψ cψ flat curvature deep jet

end KS.Stability
