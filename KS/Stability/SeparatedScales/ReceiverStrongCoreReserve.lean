import KS.Stability.SeparatedScales.ReceiverStrongFrozenGap
import KS.Stability.Reverse.JointActualStrongCorePrice
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem separated_scale_receiver_strong_core_reserve {κ C : ℝ} (hk : 0<κ) (cp : 0≤C)
    (r₀ r₁ Br : ℝ) (bp : 1≤Br) (h₀ : 0≤r₀) (h₁ : r₀<r₁) (hPos : 0<1-3*r₁^4/20) :
    ∃ B Dg : ℝ,∃ L : NNReal,0≤B ∧ 0≤Dg ∧ ∀ (Φ : ℝ→ℝ) (ε ν H : ℝ),1≤H → ContDiff ℝ 4 Φ → |ε|≤Br →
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
    (r : ℝ) (hr : 0<r) {K : ℝ} (hK : 0<K)
    {t base width : ℝ} (ht : 0<t) (hw : 0<width)
    (htI : ∀ i,t∈Icc (j i).a (j i).b)
    (buf : ∀ i x,x∈Icc base (base+width) → x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
      Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ)))
    {p dp z : CellL2} (jet : CellZeroTraceJet p dp z)
    (χ : ℝ → ℝ) (cχ : ContDiff ℝ 2 χ) (compact : HasCompactSupport χ)
    (ξ k δ η mₛ : ℝ),0<k → 0≤δ → 0≤η → η≤1/2 →
    let tol:=2*(δ+(Br+1)*η)+|k⁻¹^2-ε|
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
    let C₀ := physicalFlankReferenceCoefficients φ hφ r hr K r₀ r₁ t
    let V := fun x => iteratedDeriv 4 w x+iteratedDeriv 2 w x-deriv (w*U₀) x-wt x
    let _D := fun x => -(w x+2*(iteratedDeriv 2 w x-C₀.spatialError x))
    let _P := fun x => (V x-C₀.pressureError x)/2
    (∀ x∈Icc l u,
      let m:=physicalTwoFlankCenter φ hφ r hr t x
      let aM:=physicalTwoFlankAmplitude φ hφ r hr K t x
      let raw : Fin 5→ℝ:=![(U₀ x-mₛ)/k^3,deriv U₀ x/(k^3*k),iteratedDeriv 2 U₀ x/(k^3*k^2),
        iteratedDeriv 3 U₀ x/(k^3*k^3),iteratedDeriv 4 U₀ x/(k^3*k^4)]
      let RF : Fin 5→ℝ:=![Φ (y x),deriv Φ (y x),iteratedDeriv 2 Φ (y x),iteratedDeriv 3 Φ (y x),iteratedDeriv 4 Φ (y x)]
      iteratedDeriv 4 Φ (y x)+ε*iteratedDeriv 2 Φ (y x)+Φ (y x)*deriv Φ (y x)=0 ∧
        (∀ i,|raw i-RF i|≤δ) ∧ (∀ i,|RF i|≤Br) ∧ |(m-mₛ)/k^3|≤η ∧ |aM/k^3-1|≤η) →
    let mR:=physicalTwoFlankCenter φ hφ r hr t
    let aR:=physicalTwoFlankAmplitude φ hφ r hr K t
    let S:=fun x=>(deriv (deriv Y) x+(a x)^2*Y x)^2+(2*a x*deriv Y x+deriv a x*Y x)^2+(deriv (deriv Y) x)^2
    ∀ (δt es : ℝ),0≤δt → δt≤1 → 0≤es → es≤1 → H^4*(δt+es)^2≤1 →
      (∀ x∈Icc l u,|(U₀ x-mR x)/aR x|≤2*Br) →
      (∀ x∈Icc l u,∀ (i : ℕ), 1 ≤ i → i ≤ 4 → |iteratedDeriv i U₀ x/aR x|≤Br*k^i) →
      (∀ x∈Icc l u,∀ (i : ℕ), 1 ≤ i → i ≤ 4 → |iteratedDeriv i mR x/aR x|≤Br*es*k^i) →
      (∀ x∈Icc l u,∀ (i : ℕ), 1 ≤ i → i ≤ 4 → |iteratedDeriv i aR x/aR x|≤es*k^i) →
      (∀ x∈Icc l u,∀ (i : ℕ), 1 ≤ i → i ≤ 2 →
        |iteratedDeriv i U₀ x/aR x|≤Br*k^i*(Real.exp (-(κ*|k*(x-ξ)|))+δt)) →
    let R := fun x => 2*C₀.spatialError x*(deriv F x)^2-C₀.pressureError x*(F x)^2/2
    let Ref := fun x => -w x*(deriv (deriv F) x)^2+(w x+2*iteratedDeriv 2 w x)*(deriv F x)^2-V x*(F x)^2/2-R x
    let E := ∫ x in l..u,(deriv (deriv F) x)^2
    ∀ γ : ℝ,0≤γ → (∫ x in l..u,Ref x)+γ*(∫ x in l..u,S x)≤ -(ν-B*Real.exp (-(κ/2)*H)-17*H^4*τ-γ*Dg)*(k^3*(F ξ)^2+k*(deriv F ξ)^2+E) := by
  obtain ⟨B,L,bp',price⟩:=separated_scale_receiver_strong_frozen_gap hk cp r₀ r₁ Br bp h₀ h₁ hPos
  obtain ⟨Dg,dpos,charge⟩:=reverse_joint_actual_strong_core_price h₀ h₁ hPos hk bp
  refine ⟨B,Dg,L,bp',dpos,?_⟩
  intro Φ ε ν H hh cΦ eb ws bs vs cw cb cv tail gap n φ hφ j r hr K hp t base width ht hw htI buf p dp z jet χ cχ compact ξ k δ η mₛ kp δp ηp half tol τ ok l u y w b a bg column Y F U₀ wt C₀ V D P fit mR aR S δt es dtp dt1 ep e1 small shape jets sm sa decay R Ref E γ gp
  have ref:=price Φ ε ν H hh cΦ eb cw cb cv tail gap j r hr hp ht hw htI buf jet χ cχ compact ξ k δ η mₛ kp δp ηp half ok fit
  have sp:=charge j r hr hp ht hw htI buf jet χ cχ compact ξ k H δt es kp hh dtp dt1 ep e1 small shape jets sm sa decay
  let N:=k^3*(F ξ)^2+k*(deriv F ξ)^2+E
  change (∫ x in l..u,Ref x)≤ -(ν-B*Real.exp (-(κ/2)*H)-17*H^4*τ)*N at ref
  change (∫ x in l..u,S x)≤Dg*N at sp
  change _≤ -(ν-B*Real.exp (-(κ/2)*H)-17*H^4*τ-γ*Dg)*N
  linarith only [ref,mul_le_mul_of_nonneg_left sp gp]

end KS.Stability
