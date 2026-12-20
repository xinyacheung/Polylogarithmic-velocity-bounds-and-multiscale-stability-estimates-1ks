import KS.Stability.SeparatedScales.ReceiverStrongMacroCurvatureRegistered
import KS.Stability.SeparatedScales.ReceiverStrongMarkedCut
import KS.Stability.SeparatedScales.ReceiverStrongOneSampleCore
import KS.Stability.SeparatedScales.ReceiverStrongJointTolerances
import KS.Stability.JointWalls.PhysicalReceiverWindow
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Direct physical strong-cell estimate. The two measured wings are read
once at the actual phase, and the same measured curvature pays all
shoulders. The cutoff and the full ancestral trajectory are the ones
used by the physical IMS grid. -/
theorem separated_scale_receiver_strong_marked_registered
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
    (∃ x∈I,macroFlankLatticeHat R i x≠0 ∧ |x-mark|≤h*M) →
    |ξ-mark|≤rad → 0<k → 3*K<k^3 → k^3≤M → 0≤δ → δ≤Afit*M^(-q) →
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
  obtain ⟨B,Dg,J,L,b0,d0,j1,core⟩:=separated_scale_receiver_strong_macro_curvature_registered om ct hk hk1 D1 budget ha hκ hEx wg fg hc c1 d1 bp sp ss gain loss
  let low:=min (1-3*(5/4:ℝ)^4/20) (17/20)
  let ε:=min (μ/(16*(Dg+1))) (min μ low/112)
  obtain ⟨floor,f1,ep,use⟩:=core μ np
  have sm : 4*(ε/8)≤1/4:=by
    have ecap : ε≤min μ low/112:=min_le_right _ _
    have lb : low≤1:=by norm_num [low]
    linarith only [ecap,min_le_right μ low,lb]
  have Ap : 0<Afit+1:=by linarith only [ap]
  have eSmall:=(tendsto_rpow_neg_atTop qp).eventually_lt_const (by positivity : 0<(1/4)/(Afit+1))
  obtain ⟨mS,S⟩:=eventually_atTop.1 (separated_scale_receiver_strong_one_sample_core hc qp (by linarith only [qr] : q+4*c/3<d) lp)
  obtain ⟨mG,G⟩:=eventually_atTop.1 (separated_scale_receiver_strong_marked_cut Γ ℒ D c d gp lp D1 c1 d1)
  obtain ⟨mE,small⟩:=eventually_atTop.1 eSmall
  obtain ⟨mT,tol⟩:=eventually_atTop.1 (separated_scale_receiver_strong_joint_tolerances hc qp qr.le qk om lp bp (zero_le_one.trans j1) Ap.le b0 L.coe_nonneg np)
  let stop:=max floor (max mS (max mG (max mE mT)))
  refine ⟨ε/8,ep,sm,stop,f1.trans (le_max_left ..),?_⟩
  intro φ hφ V₀ n amps M V1 high w t ht j base width I U K h T W rad R H Rpos i lab mark ξ m k δ E εw strip active near kp strong ku δ0 δfit Efit eps mc ac a₁ a₂ l u Φ cΦ bounds tails ode ws bs vs cw cb cv tail gap y fit ℓ pre post pl up ψ cψ flat curvature deep p dp z jet χ wt b slope mat Q col X
  have hF : floor≤M:=(le_max_left ..).trans high
  have hS0:= (le_max_right ..).trans high
  have hG0:= (le_max_right ..).trans hS0
  have hT0:= (le_max_right ..).trans hG0
  have hm:=f1.trans hF
  have vp:=zero_lt_one.trans_le hm
  have hw:=w.wide t (mem_Icc_of_Ioo ht)
  obtain ⟨la,bu,geom,edge,support⟩:=G M ((le_max_left ..).trans hG0) i hw.le strip active near kp (by linarith only [strong,Real.rpow_pos_of_pos vp (1-c)] : K≤k^3)
  have shell:=tol M ((le_max_right ..).trans hT0)
  have H1 : 1≤H:=shell.1
  have coreRoom : Icc a₁ a₂⊆Icc l u:=Icc_subset_Icc la bu
  let last:=Fin.last n
  have baseI : base∈I:=⟨le_rfl,by linarith only [hw]⟩
  have times i:=w.time i (mem_Icc_of_Ioo ht)
  have nearWall i x (hx : x∈I):=w.space i t (mem_Icc_of_Ioo ht) x hx
  have r1 : R≤1:=Real.rpow_le_one_of_one_le_of_nonpos hm (by linarith only [d1])
  obtain ⟨_,_,box⟩:=separated_scale_receiver_strong_outer_room
  obtain ⟨_,left,right,_⟩:=box (w.history last) hm (zero_le_one.trans D1) (times _) (nearWall last base baseI) Rpos r1 geom
  have tp : 0<t:=w.start.trans ht.1
  have mass0:=le_trans (abs_nonneg _) mc
  have k3:=pow_pos kp 3
  have qpos:=Real.rpow_pos_of_pos vp (-q)
  let η:=E/k^3+M^(-q)
  have η0 : 0≤η:=add_nonneg (div_nonneg mass0 k3.le) qpos.le
  have fitη : η≤(Afit+1)*M^(-q):=by dsimp only [η];linarith only [Efit]
  have zsmall : (Afit+1)*M^(-q)≤1/4:=by
    have e:=(lt_div_iff₀ Ap).mp (small M ((le_max_left ..).trans hT0))
    linarith only [e]
  have fitMore : Afit*M^(-q)≤(Afit+1)*M^(-q):=by linarith only [qpos]
  have eb : |εw|≤Bfit:=(eps.trans (fitMore.trans zsmall)).trans (by linarith only [bp])
  have kl : K≤k^3:=by linarith only [strong,Real.rpow_pos_of_pos vp (1-c)]
  have paid:=shell.2.2 k δ η εw kp kl δ0 (δfit.trans fitMore) η0 fitη (eps.trans fitMore)
  obtain ⟨δ1,η1,ok,e1,smH,slot⟩:=paid
  have anchors:=S M ((le_max_left ..).trans hS0) tp Rpos k (j last).speed ξ m E kp strong
    (fun x xx=>left x (coreRoom xx)) (fun x xx=>right x (coreRoom xx)) mc ac (fitη.trans zsmall)
  have cut:=macro_flank_lattice_cutoff R Rpos i
  have realDeep (x : ℝ) (_ : x∈Icc l u) (nz : X x≠0) : (j last).age*M^(2-κ)/2≤(j last).bareObservation 0 0 t x:=by
    apply deep x
    by_contra miss
    have ext : (x-base)/width≤0 ∨ 1≤(x-base)/width:=by
      rcases le_or_gt x base with h|h
      · exact Or.inl (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hw.le)
      · exact Or.inr ((le_div_iff₀ hw).mpr (by linarith only [le_of_not_gt (fun u=>miss ⟨h,u⟩)]))
    have z0:=((zero_trace_jet_C1 jet).outside ((x-base)/width) ext).1
    exact nz (by dsimp only [X,col];rw [z0];ring)
  have far : (s/decay)*Real.log M≤H:=mul_le_mul_of_nonneg_right long (Real.log_nonneg hm)
  exact use Φ εw H H1 cΦ eb bounds tails cw cb cv tail gap V₀ n V1 hF w.history t base width hw times nearWall l u ξ k δ η m kp δ0 δ1 η0 η1 la bu geom Rpos jet χ cut.1 cut.2.1 (fun z hz=>Or.inr (edge z hz))
    kl ku ok e1 smH shell.2.1 slot fit (fun x xx=>⟨ode (y x),anchors x xx⟩)
    pre post pl up ψ cψ flat curvature far (support col) realDeep

end KS.Stability
