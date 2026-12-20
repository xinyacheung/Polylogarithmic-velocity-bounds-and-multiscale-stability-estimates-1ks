import KS.Stability.SeparatedScales.ReceiverStrongJoint
import KS.Stability.SeparatedScales.ReceiverStrongMacroForm
import KS.Stability.SeparatedScales.ReceiverStrongJointReserve
import KS.Stability.SeparatedScales.ReceiverStrongInnerOnly
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Signed ancestral form on an actual deep cell, from an independently certified normalized front and physical local measurements. -/
theorem separated_scale_receiver_strong_macro_registered {decay Ct κ D α c d Bfit Cfit : ℝ}
    (om : 0<decay) (ct : 0≤Ct) (hk : 0<κ) (hk1 : κ≤1) (D1 : 1≤D) (budget : 4+κ<D*(κ/2000))
    (ha : 0<α) (hκ : 2*κ<α) (hEx : 0<4/3-α-2*κ)
    (wg : α+2*κ<4*c/3) (fg : α+2*κ+4*c<d) (hc : 0≤c) (c1 : c≤1) (d1 : d≤1/3)
    (bp : 1≤Bfit) (cfp : 0≤Cfit)
    (loss : α+2*κ=3/10000000000+2/10000000000) :
    ∃ B Dg J : ℝ,∃ L : NNReal,0≤B ∧ 0≤Dg ∧ 1≤J ∧ ∀ μ : ℝ,0<μ →
    let low₀:=min (1-3*(5/4:ℝ)^4/20) (17/20)
    let ε:=min (μ/(16*(Dg+1))) (min μ low₀/112)
    let _η:=min μ low₀/32
    ∃ floor : ℝ,1≤floor ∧ 0<ε/8 ∧ ∀ (Φ : ℝ→ℝ) (εw H : ℝ),1≤H → ContDiff ℝ 4 Φ → |εw|≤Bfit →
    let wₛ:=fun z=>flankReferenceProfile (31/25) (5/4) (Φ z)
    let bₛ:=fun z=> -(2*iteratedDeriv 2 wₛ z)
    let vₛ:=fun z=>(iteratedDeriv 4 wₛ z+εw*iteratedDeriv 2 wₛ z-deriv (wₛ*Φ) z)/2
    Continuous wₛ → Continuous bₛ → Continuous vₛ →
    (∀ x,H≤|x| → |bₛ x|≤Ct*Real.exp (-decay*|x|) ∧ |vₛ x|≤Ct*Real.exp (-decay*|x|)) →
    (∀ (G : ℝ → ℝ),ContDiff ℝ 1 G → (∀ l u,AbsolutelyContinuousOnInterval (deriv G) l u) →
      Integrable (fun x => (deriv (deriv G) x)^2) →
      μ*((G 0)^2+(deriv G 0)^2+(∫ x,(deriv (deriv G) x)^2))≤
        ∫ x,wₛ x*(deriv (deriv G) x)^2+bₛ x*(deriv G x)^2+vₛ x*(G x)^2) →
    ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (V₀ : ℝ) (n : ℕ),let amps:=scaleAmplitude V₀ (κ/2000)
    let M:=amps n
    1≤V₀ → floor≤M → ∀ recv : (i : Fin (n+1))→HLProtectedReceiver φ hφ (amps i.val) D α,
    let j:=fun i=>(recv i).layer
    ∀ t base width : ℝ,0<width → (∀ i,t∈Icc (recv i).start (recv i).finish) →
    (∀ i x,x∈Icc base (base+width) → |x-(recv i).center t|≤3*(recv i).width) →
    ∀ l u ξ k δ ηfit mₛ : ℝ,0<k → 0≤δ → δ≤1 → 0≤ηfit → ηfit≤1/2 →
    let a₁:=ξ-H/k
    let a₂:=ξ+H/k
    l≤a₁ → a₂≤u → (∀ x∈Icc l u,|x-base|≤M^D*M) →
    let r:=M^(-1/3+d)
    ∀ hr : 0<r, let K:=M^(1-c)
    let r₀ : ℝ:=31/25
    let r₁ : ℝ:=5/4
    let C:=physicalFlankReferenceCoefficients φ hφ r hr K r₀ r₁ t
    let w:=physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t
    ∀ {p dp z : CellL2} (jet : CellZeroTraceJet p dp z)
    (χ : ℝ→ℝ) (cχ : ContDiff ℝ 2 χ) (compact : HasCompactSupport χ)
    (edge : ∀ x,x=l ∨ x=u → (x≤base ∨ base+width≤x) ∨ (χ x=0 ∧ deriv χ x=0)),
    let bg := fun x => (∑ i,(j i).observe 0 0 x t) + (-(Real.log (physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t x))/2)
    let column := fun x => Real.exp (bg x)*((Real.sqrt width)⁻¹*jetRep z ((x-base)/width))
    let Y := fun x => χ x*column x
    let U := physicalKSHeightSlope φ hφ t
    let wt := fun x => deriv (fun s => physicalTwoFlankWeight φ hφ r hr K r₀ r₁ s x) t
    let b := fun x => -(Real.log (w x))/2
    let a := deriv b
    let F := fun x => Real.exp (b x)*Y x
    let m := fun x => deriv U x/2+(wt x+U x*deriv w x)/(2*w x)
    let _Pure := fun x => -(deriv (deriv Y) x+(a x)^2*Y x)^2+
      (2*a x*deriv Y x+deriv a x*Y x)^2+(deriv Y x)^2-(a x*Y x)^2+m x*(Y x)^2
    let V := fun x => iteratedDeriv 4 w x+iteratedDeriv 2 w x-deriv (w*U) x-wt x
    let R := fun x => 2*C.spatialError x*(deriv F x)^2-C.pressureError x*(F x)^2/2
    let _Ref := fun x => -w x*(deriv (deriv F) x)^2+
      (w x+2*iteratedDeriv 2 w x)*(deriv F x)^2-V x*(F x)^2/2-R x
    let _S := fun x => (deriv (deriv Y) x+(a x)^2*Y x)^2+(2*a x*deriv Y x+deriv a x*Y x)^2+(deriv (deriv Y) x)^2
    let _m₀' := min (1-3*r₁^4/20) (17/20)
    let A := deriv (fun x => ∑ i,(j i).observe 0 0 x t)
    let σ := fun x => A x+a x
    let Δ := fun x => ∑ i,(j i).θ*(deriv ((j i).bareObservation 0 0 t) x)^2
    let geo := fun x => ∑ i,(j i).θ/2*((j i).observedGeometry 0 0 t x)
    let feet := fun x => ∑ i,(j i).θ*(j i).observedFootError 0 0 (t,x)
    let Θ := ∑ i,(j i).θ
    let e := physicalKSHeightLinearTerm φ hφ t
    let mat := fun x => (wt x+U x*deriv w x)/(2*w x)
    let full := fun x => jointSpatialDensity (σ x) (deriv σ x) (2*(physicalFiniteSignedWeakPressure j 0 0 (t,x)+mat x)) (Y x) (deriv Y x) (deriv (deriv Y) x)
    let _adj := fun x => full x+(Θ*e x/2-feet x/2+geo x+Δ x/16)*(Y x)^2
    K≤k^3 → k^3≤M →
    let tol:=2*(δ+(2*(Bfit+1)+1)*ηfit)+|k⁻¹^2-εw|
    let es:=J*((M/K*r⁻¹)/k)
    tol≤1 → es≤1 → H^4*(δ+es)^2≤1 →
    B*Real.exp (-(decay/2)*H)≤μ/8 → 17*H^4*((L:ℝ)*tol+|εw|)≤μ/8 →
    let y:=fun x=>k*(x-ξ)
    (∀ x∈Icc a₁ a₂,|(U x-mₛ)/k^3-Φ (y x)|≤δ ∧ ∀ (i:ℕ),1 ≤ i → i ≤ 4 →
      |iteratedDeriv i U x/(k^3*k^i)-iteratedDeriv i Φ (y x)|≤δ) →
    (∀ x∈Icc a₁ a₂,|Φ (y x)|≤Bfit ∧ ∀ (i:ℕ),1 ≤ i → i ≤ 4 →
      |iteratedDeriv i Φ (y x)|≤Bfit*Real.exp (-(decay*|y x|))) →
    (∀ x∈Icc a₁ a₂,iteratedDeriv 4 Φ (y x)+εw*iteratedDeriv 2 Φ (y x)+Φ (y x)*deriv Φ (y x)=0 ∧
      |(physicalTwoFlankCenter φ hφ r hr t x-mₛ)/k^3|≤ηfit ∧
      |physicalTwoFlankAmplitude φ hφ r hr K t x/k^3-1|≤ηfit) →
    let _ν:=μ-B*Real.exp (-(decay/2)*H)-17*H^4*((L:ℝ)*tol+|εw|)-(2*ε)*Dg
    let _tr:=k^3*(F ξ)^2+k*(deriv F ξ)^2
    (∀ x,x∈Icc l a₁ ∨ x∈Icc a₂ u → ∀ i, 1 ≤ i → i ≤ 4 → |iteratedDeriv i U x|≤Cfit*K^(1+(i:ℝ)/3)) →
    let _raw := fun x => full x+(geo x+Δ x/16)*(Y x)^2
    tsupport Y⊆Icc l u →
    (∀ x∈Icc l u,Y x≠0 → (j (Fin.last n)).age*M^(2-κ)/2≤(j (Fin.last n)).bareObservation 0 0 t x) →
    let G₀ := fun x => (j (Fin.last n)).θ/2*((j (Fin.last n)).observedGeometry 0 0 t x)
    let _rem := fun x => full x+(geo x-G₀ x+Δ x/16)*(Y x)^2
    macroFlankForm σ (fun x=>physicalFiniteSignedWeakPressure j 0 0 (t,x)+mat x) Y+4*(ε/8)*(∫ x,(deriv (deriv Y) x)^2)≤
      -(M^(4/3-α-2*κ)/512)*(∫ x,(Y x)^2) := by
  obtain ⟨B,Dg,J,L,j1,bp',dp',inside⟩:=separated_scale_receiver_strong_inner_only om ct (31/25) (5/4) Bfit bp (by norm_num) (by norm_num) (by norm_num) d
  obtain ⟨Cb,cb,cover⟩:=separated_scale_receiver_strong_outer_room
  refine ⟨B,Dg,J,L,bp',dp',j1,?_⟩
  intro μ np low₀ ε η
  have lp : 0<low₀:=by norm_num [low₀]
  obtain ⟨Epos,ηp,reserve⟩:=separated_scale_receiver_strong_joint_reserve np lp dp'
  obtain ⟨floor,f1,joint⟩:=separated_scale_receiver_strong_joint hk hk1 D1 budget ha hκ hEx wg fg hc c1 d1 Epos ηp bp cfp loss
  refine ⟨floor,f1,by exact div_pos Epos (by norm_num),?_⟩
  intro Φ εw H hh cΦ eb ws bs vs cw cb' cv tail gap φ hφ V₀ n amps M h0 high recv j t base width hw times near l u ξ k δ ηfit mₛ kp δp dsmall ηpos ηhalf a₁ a₂ la bu geom r hr K r₀ r₁ C w p dp z jet χ cχ compact edge bg column Y U wt b a F m Pure V R Ref S low A σ Δ geo feet' Θ e mat full adj kl ku tol es ok e1 sm tailSmall slotSmall y fit wave anchor ν tr weak raw support deep G₀ rem
  have lu : a₁≤a₂:=by dsimp only [a₁,a₂];linarith only [div_nonneg (zero_le_one.trans hh) kp.le]
  have M1:=f1.trans high
  have vp:=zero_lt_one.trans_le M1
  have K1 : 1≤K:=Real.one_le_rpow M1 (sub_nonneg.mpr c1)
  have inc : base∈Icc base (base+width):=⟨le_rfl,by linarith only [hw]⟩
  have amp (i : Fin (n+1)) : 1≤amps i.val:=Real.one_le_rpow h0 (pow_nonneg (by linarith only [hk1]) _)
  have age (i : Fin (n+1)) : 1≤(j i).age:=by rw [(recv i).age];exact Real.one_le_rpow (amp i) (zero_le_one.trans D1)
  have point (i : Fin (n+1)) (x : ℝ) (hx : x∈Icc base (base+width)):=finite_HL_receiver_point_data (recv i) (amp i) (times i) (near i x hx)
  let last:=Fin.last n
  have past : ProtectedActualFootPast φ hφ (j last).speed t base M:=(point last base inc).2.2.1
  have tp : 0<t:=past.2.1.trans_le (sub_le_self _ (by positivity))
  have r1 : r≤1:=Real.rpow_le_one_of_one_le_of_nonpos M1 (by linarith only [d1])
  obtain ⟨_,left,right,_⟩:=cover (recv last) M1 (zero_le_one.trans D1) (times _) (near last base inc) hr r1 geom
  have buf (i : Fin (n+1)) (x : ℝ) (hx : x∈Icc base (base+width)) :
      x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ)):=by
    obtain ⟨lo,hi⟩:=(point i x hx).2.1
    have pos:=mul_nonneg (zero_le_one.trans (age i)) (j i).L.coe_nonneg
    simp only [zero_mul,add_zero];constructor <;> linarith only [lo,hi,pos]
  have sub : Icc a₁ a₂⊆Icc l u:=Icc_subset_Icc la bu
  have inner:=inside Φ εw μ H hh cΦ eb cw cb' cv tail gap j M c M1 hc K1 tp hw (fun i=>(point i base inc).1) buf jet χ cχ compact ξ k δ ηfit mₛ kp δp ηpos ηhalf ok (2*ε) (by positivity) (j last).speed (fun x xx=>left x (sub xx)) (fun x xx=>right x (sub xx)) dsmall e1 sm fit wave anchor
  have registration (x : ℝ) (xx : x∈Icc a₁ a₂) (_ : x∈Ioo base (base+width)) :
      ∃ k δ ηfit mₛ s : ℝ,∃ ref : ℕ→ℝ,0<k ∧ K≤k^3 ∧ k^3≤M ∧ 0≤δ ∧ δ≤1 ∧ ηfit≤1/2 ∧
        |physicalTwoFlankAmplitude φ hφ r hr K t x/k^3-1|≤ηfit ∧
        |(physicalTwoFlankCenter φ hφ r hr t x-mₛ)/k^3|≤ηfit ∧
        |(U x-mₛ)/k^3-s|≤δ ∧ |s|≤Bfit ∧
        (∀ (i:ℕ), 1 ≤ i → i ≤ 4 → |iteratedDeriv i U x/(k^3*k^i)-ref i|≤δ) ∧
        ∀ (i:ℕ), 1 ≤ i → i ≤ 4 → |ref i|≤Bfit:=by
    refine ⟨k,δ,ηfit,mₛ,Φ (y x),fun i=>iteratedDeriv i Φ (y x),kp,kl,ku,δp,dsmall,ηhalf,(anchor x xx).2.2,(anchor x xx).2.1,(fit x xx).1,(wave x xx).1,(fit x xx).2,?_⟩
    intro i h1 h4
    exact ((wave x xx).2 i h1 h4).trans (mul_le_of_le_one_right (zero_le_one.trans bp) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg om.le (abs_nonneg _)))))
  have Hpaid:=joint V₀ n h0 high recv t base width hw times near l a₁ a₂ u ν tr la lu bu geom hr jet χ cχ compact edge registration weak inner support deep
  obtain ⟨nlo,clo⟩:=reserve _ _ tailSmall slotSmall
  have npos : 0≤ν:=(by positivity : 0≤μ/2).trans nlo
  have cl : 0≤min ν low-2*η-14*ε:=(by exact div_nonneg (le_min np.le lp.le) (by norm_num) : 0≤min μ low₀/4).trans clo
  have trp : 0≤tr:=by dsimp only [tr];positivity
  have ou := (la.trans lu).trans bu
  let debt:=ν*tr+(min ν low-2*η-14*ε)*(∫ x in l..u,(deriv (deriv F) x)^2)
  have pay : 0≤debt:=add_nonneg (mul_nonneg npos trp) (mul_nonneg cl (intervalIntegral.integral_nonneg ou (fun _ _=>sq_nonneg _)))
  have htI i:=(point i base inc).1
  have θ (i : Fin (n+1)) : 0≤(j i).θ:=by rw [(recv i).weight];exact Real.rpow_nonneg (zero_le_one.trans (amp i)) _
  have Kp:=zero_lt_one.trans_le K1
  have h₀ : 0≤r₀:=by norm_num [r₀]
  have h₁ : r₀<r₁:=by norm_num [r₀,r₁]
  have hp : 0<1-3*r₁^4/20:=by norm_num [r₁]
  have pos (x : ℝ) : 0<w x:=by have bound:=physicalTwoFlankWeight_bounds φ hφ r hr K h₀ h₁ hp t x;exact bound.1.trans_le bound.2.1
  have cw : ContDiff ℝ 2 w:=(physicalTwoFlankWeight_space_contDiff φ hφ r hr Kp r₀ r₁ tp).of_le (by decide)
  have cb : ContDiff ℝ 2 b:=((cw.log (fun x=>(pos x).ne')).neg).div_const 2
  obtain ⟨cy,dz,ac,i₀,i₁,i₂,wall⟩:=reverse_joint_flank_canonical_regularity j r hr Kp h₀ h₁ hp jet t base width tp hw htI buf
  obtain ⟨cy',_,_,ii,out⟩:=reverse_joint_localized_pure_test column χ base (base+width) cy (ac base (base+width)) dz i₀ i₁ i₂ cχ compact
  have N : MemLp Y 2 volume:=cy'.continuous.memLp_of_hasCompactSupport compact.mul_right
  have outside x (hx : x∉Ioo base (base+width)) : Y x=0 ∧ deriv Y x=0:=out x (Or.inl (wall x (by by_contra! h;exact hx h)))
  have price:=separated_scale_receiver_strong_macro_form j tp hw ou htI θ buf Y b (fun x=>physicalFiniteSignedWeakPressure j 0 0 (t,x)+mat x)
    cy' cb N ii support outside ε (M^(4/3-α-2*κ)/128) debt Epos.le pay Hpaid.1 (by simpa only [debt,←add_assoc] using Hpaid.2)
  apply price.trans
  have mpos : 0≤∫ x,(Y x)^2:=integral_nonneg (fun _=>sq_nonneg _)
  have x0 : 0≤M^(4/3-α-2*κ):=Real.rpow_nonneg vp.le _
  exact mul_le_mul_of_nonneg_right (by linarith only [x0]) mpos

end KS.Stability
