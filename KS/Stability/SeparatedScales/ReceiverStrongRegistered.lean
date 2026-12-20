import KS.Stability.SeparatedScales.ReceiverStrongOuter
import KS.Stability.SeparatedScales.ReceiverStrongParameters
import KS.Stability.SeparatedScales.ReceiverStrongShoulders
import KS.Stability.SeparatedScales.ReceiverStrongArray
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- A raw microscopic fit on one outer box supplies the normalized
spectral slots, all actual parameter jets and both weak shoulders. -/
theorem separated_scale_receiver_strong_registered {κ C : ℝ} (hk : 0<κ) (cp : 0≤C)
    (r₀ r₁ Br : ℝ) (bp : 1≤Br) (h₀ : 0≤r₀) (h₁ : r₀<r₁) (hPos : 0<1-3*r₁^4/20)
    (C_U d η₀ : ℝ) (cpU : Br+1≤C_U) (dp : 0<d) (ηp : 0<η₀) :
    ∃ B Dg m₀ Bm B₂ B₀ J : ℝ,∃ L : NNReal,1≤J ∧ 0≤B ∧ 0≤Dg ∧ 1≤m₀ ∧ 0≤Bm ∧ 0≤B₂ ∧ 0≤B₀ ∧ ∀ (Φ : ℝ→ℝ) (ε ν H : ℝ),1≤H → ContDiff ℝ 4 Φ → |ε|≤Br →
    let wₛ:=fun z=>flankReferenceProfile r₀ r₁ (Φ z)
    let bₛ:=fun z=> -(2*iteratedDeriv 2 wₛ z)
    let vₛ:=fun z=>(iteratedDeriv 4 wₛ z+ε*iteratedDeriv 2 wₛ z-deriv (wₛ*Φ) z)/2
    Continuous wₛ → Continuous bₛ → Continuous vₛ →
    (∀ x,H≤|x| → |bₛ x|≤C*Real.exp (-κ*|x|) ∧ |vₛ x|≤C*Real.exp (-κ*|x|)) →
    (∀ (G : ℝ → ℝ),ContDiff ℝ 1 G → (∀ l u,AbsolutelyContinuousOnInterval (deriv G) l u) →
      Integrable (fun x => (deriv (deriv G) x)^2) →
      ν*((G 0)^2+(deriv G 0)^2+(∫ x,(deriv (deriv G) x)^2))≤
        ∫ x,wₛ x*(deriv (deriv G) x)^2+bₛ x*(deriv G x)^2+vₛ x*(G x)^2) →
    ∀ {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
    (M c : ℝ) (hM : 1≤M),m₀≤M → 0≤c →
    let r:=M^(-1/3+d)
    let hr:=Real.rpow_pos_of_pos (zero_lt_one.trans_le hM) (-1/3+d)
    let K:=M^(1-c)
    1≤K → ∀
    {t base width : ℝ} (ht : 0<t) (hw : 0<width)
    (htI : ∀ i,t∈Icc (j i).a (j i).b)
    (buf : ∀ i x,x∈Icc base (base+width) → x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
      Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ)))
    {p dp z : CellL2} (jet : CellZeroTraceJet p dp z)
    (χ : ℝ → ℝ) (cχ : ContDiff ℝ 2 χ) (compact : HasCompactSupport χ)
    (ξ k δ η mₛ : ℝ),0<k → 0≤δ → 0≤η → η≤1/2 →
    let tol:=2*(δ+(2*(Br+1)+1)*η)+|k⁻¹^2-ε|
    let τ:=(L:ℝ)*tol+|ε|
    tol≤1 →

    let l := ξ-H/k
    let u := ξ+H/k
    let y := fun x => k*(x-ξ)
    let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t
    let b := fun x => -(Real.log (w x))/2
    let a := deriv b
    let bg := fun x => (∑ i,(j i).observe 0 0 x t) + b x
    let column := fun x => Real.exp (bg x)*((Real.sqrt width)⁻¹*jetRep z ((x-base)/width))
    let Y := fun x => χ x*column x
    let F := fun x => Real.exp (b x)*Y x
    let U₀ := physicalKSHeightSlope φ hφ t
    let wt := fun x => deriv (fun s => physicalTwoFlankWeight φ hφ r hr K r₀ r₁ s x) t
    let S:=fun x=>(deriv (deriv Y) x+(a x)^2*Y x)^2+(2*a x*deriv Y x+deriv a x*Y x)^2+(deriv (deriv Y) x)^2
    ∀ γ : ℝ,0≤γ → ∀ outerL outerU speed : ℝ,outerL≤l → u≤outerU →
    (∀ x∈Icc outerL outerU,|U₀ x-speed|≤M) →
    (∀ x∈Icc outerL outerU,∀ y,r⁻¹*(x-y)∈Icc (1:ℝ) 2 → |U₀ y-speed|≤M) →
    (∀ x∈Icc outerL outerU,∀ y,(-r)⁻¹*(x-y)∈Icc (1:ℝ) 2 → |U₀ y-speed|≤M) →
    (∀ x∈Icc outerL outerU,∀ (i:ℕ), 1 ≤ i → i ≤ 4 → |iteratedDeriv i U₀ x|≤C_U*M^(1+(i:ℝ)/3)) →
    k^3≤M → δ≤1 → δ≤M^(-(7*c/3)) → (7*c/3)*Real.log M≤κ*H →
    let er:=(M/K*r⁻¹)/k
    let es:=J*er
    es≤1 → H^4*(δ+es)^2≤1 →
    (∀ x∈Icc outerL outerU,|(U₀ x-mₛ)/k^3-Φ (y x)|≤δ ∧
      ∀ (i:ℕ), 1 ≤ i → i ≤ 4 → |iteratedDeriv i U₀ x/(k^3*k^i)-iteratedDeriv i Φ (y x)|≤δ) →
    (∀ x∈Icc outerL outerU,|Φ (y x)|≤Br ∧
      ∀ (i:ℕ), 1 ≤ i → i ≤ 4 → |iteratedDeriv i Φ (y x)|≤Br*Real.exp (-(κ*|y x|))) →
    (∀ x∈Icc l u,iteratedDeriv 4 Φ (y x)+ε*iteratedDeriv 2 Φ (y x)+Φ (y x)*deriv Φ (y x)=0 ∧
      |(physicalTwoFlankCenter φ hφ r hr t x-mₛ)/k^3|≤η ∧
      |physicalTwoFlankAmplitude φ hφ r hr K t x/k^3-1|≤η) →
    (∀ x,x=outerL ∨ x=outerU → (x≤base ∨ base+width≤x) ∨ (χ x=0 ∧ deriv χ x=0)) →
    let ν₀:=ν-B*Real.exp (-(κ/2)*H)-17*H^4*τ-γ*Dg
    let low:=min (1-3*r₁^4/20) (17/20)
    let W:=1+2*B₂*K^(2/3:ℝ)
    let P₀:=B₀*K^(4/3:ℝ)/2
    let m:=fun x=>deriv U₀ x/2+(wt x+U₀ x*deriv w x)/(2*w x)
    let Pure:=fun x=> -(deriv (deriv Y) x+(a x)^2*Y x)^2+(2*a x*deriv Y x+deriv a x*Y x)^2+
      (deriv Y x)^2-(a x*Y x)^2+m x*(Y x)^2
    (∫ x in outerL..outerU,Pure x)+γ*(∫ x in l..u,S x)+ν₀*(k^3*(F ξ)^2+k*(deriv F ξ)^2)+
      (min ν₀ low-2*η₀)*(∫ x in outerL..outerU,(deriv (deriv F) x)^2)≤
      ((P₀+(W/2)^2/η₀)/low+Bm*M^(4/3+4*c-d))*(∫ x in outerL..outerU,(Y x)^2) := by
  let Big:=2*(Br+1)
  have big : 1≤Big:=by dsimp only [Big];linarith only [bp]
  have bb : Br≤Big:=by dsimp only [Big];linarith only [bp]
  obtain ⟨B,Dg,m₀,Bm,B₂,B₀,L,bpos,dpos,m1,mb,b2,b0,outer⟩:=separated_scale_receiver_strong_outer hk cp r₀ r₁ Big big h₀ h₁ hPos C_U d η₀ (by linarith only [bp,cpU]) dp ηp
  obtain ⟨J,jp,param⟩:=separated_scale_receiver_strong_parameters bp
  refine ⟨B,Dg,m₀,Bm,B₂,B₀,J,L,jp,bpos,dpos,m1,mb,b2,b0,?_⟩
  intro Φ ε ν H hh cΦ eb ws bs vs cw cb cv tail gap n φ hφ j M c hM large hc r hr K K1 t base width ht hw htI buf p dp' z jet χ cχ compact ξ k δ η mₛ kp δp ηp' half tol τ ok l u y w b a bg column Y F U₀ wt S γ gp outerL outerU speed ol ou center left right raw kcap d1 fitδ long er es e1 small fitB waveB anchor edge ν₀ low W P₀ m Pure
  have Bp:=zero_le_one.trans bp
  have km : K≤M:=by simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hM (by linarith only [hc] : 1-c≤1))
  have ep : 0≤er:=by dsimp only [er];positivity
  have jep : 0≤es:=mul_nonneg (zero_le_one.trans jp) ep
  have short : er≤1:=(le_mul_of_one_le_left ep jp).trans e1
  have lu : l≤u:=by dsimp only [l,u];linarith only [div_nonneg (zero_le_one.trans hh) kp.le]
  have inc : Icc l u⊆Icc outerL outerU:=Icc_subset_Icc ol ou
  have refb (x : ℝ) (xx : x∈Icc outerL outerU) (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 4) : |iteratedDeriv i Φ (y x)|≤Br :=
    ((waveB x xx).2 i lo hi).trans (mul_le_of_le_one_right Bp (Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hk.le (abs_nonneg (y x))])))
  have parts (x : ℝ) (xx : x∈Icc l u):=param ht r hr K M k speed x ξ mₛ κ δ η (zero_lt_one.trans_le K1) km kp δp d1 half short Φ (left x (inc xx)) (right x (inc xx)) (anchor x xx).2.1 (anchor x xx).2.2 (fitB x (inc xx)).1 (waveB x (inc xx)).1 (fitB x (inc xx)).2 (refb x (inc xx)) (fun i a b=>(waveB x (inc xx)).2 i a (b.trans (by decide)))
  apply outer Φ ε ν H hh cΦ (eb.trans bb) cw cb cv tail gap j M c hM large hc K1 ht hw htI buf jet χ cχ compact ξ k δ η mₛ kp δp ηp' half ok _ δ es δp d1 jep e1 small (fun x xx=>(parts x xx).1) (fun x xx=>(parts x xx).2.1) (fun x xx=>(parts x xx).2.2.1) (fun x xx=>(parts x xx).2.2.2.1) (fun x xx=>(parts x xx).2.2.2.2) γ gp outerL outerU speed ol ou center left right raw _ edge
  · intro x xx
    have rows:=separated_scale_receiver_strong_array U₀ Φ x (y x) mₛ k δ Br (fitB x (inc xx)).1 (waveB x (inc xx)).1 (fitB x (inc xx)).2 (refb x (inc xx))
    exact ⟨(anchor x xx).1,rows.1,fun i=>(rows.2 i).trans bb,(anchor x xx).2⟩
  · intro x shoulder i i1 i4
    have xx : x∈Icc outerL outerU:=shoulder.elim (fun h=>⟨h.1,h.2.trans (lu.trans ou)⟩) (fun h=>⟨(ol.trans lu).trans h.1,h.2⟩)
    have far : H≤|k*(x-ξ)|:=by
      rcases shoulder with sh|sh
      · have d : x-ξ≤ -(H/k):=by have hl : x≤ξ-H/k:=sh.2;linarith only [hl]
        have v:=(div_le_iff₀ kp).mp (show H/k≤ξ-x by linarith only [d])
        linarith only [neg_le_abs (k*(x-ξ)),v]
      · have d : H/k≤x-ξ:=by have hr : ξ+H/k≤x:=sh.1;linarith only [hr]
        have v:=(div_le_iff₀ kp).mp d
        linarith only [le_abs_self (k*(x-ξ)),v]
    exact (separated_scale_receiver_strong_shoulders hM kp kcap hc Bp hk long fitδ U₀ Φ x far (fitB x xx).2 (waveB x xx).2 i i1 i4).trans (mul_le_mul_of_nonneg_right cpU (Real.rpow_nonneg (zero_le_one.trans K1) _))

end KS.Stability
