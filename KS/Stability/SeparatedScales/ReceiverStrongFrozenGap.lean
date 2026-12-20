import KS.Stability.SeparatedScales.ReceiverStrongSlots
import KS.Stability.Reverse.JointActualFrozenCoreGap
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem separated_scale_receiver_strong_frozen_gap {κ C : ℝ} (hk : 0<κ) (cp : 0≤C)
    (r₀ r₁ Br : ℝ) (bp : 1≤Br) (h₀ : 0≤r₀) (h₁ : r₀<r₁) (hPos : 0<1-3*r₁^4/20) :
    ∃ B : ℝ,∃ L : NNReal,0≤B ∧ ∀ (Φ : ℝ→ℝ) (ε ν H : ℝ),1≤H → ContDiff ℝ 4 Φ → |ε|≤Br →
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
    let _a := deriv b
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
    let R := fun x => 2*C₀.spatialError x*(deriv F x)^2-C₀.pressureError x*(F x)^2/2
    let Ref := fun x => -w x*(deriv (deriv F) x)^2+(w x+2*iteratedDeriv 2 w x)*(deriv F x)^2-V x*(F x)^2/2-R x
    let E := ∫ x in l..u,(deriv (deriv F) x)^2
    (∫ x in l..u,Ref x)≤ -(ν-B*Real.exp (-(κ/2)*H)-17*H^4*τ)*(k^3*(F ξ)^2+k*(deriv F ξ)^2+E) := by
  obtain ⟨B,bpos,price⟩:=reverse_joint_actual_frozen_core_gap hk cp
  obtain ⟨L,slots⟩:=separated_scale_receiver_strong_slots r₀ r₁ Br bp h₀ h₁ hPos
  refine ⟨B,L,bpos,?_⟩
  intro Φ ε ν H hh cΦ eb ws bs vs cw cb cv tail gap n φ hφ j r hr K hp t base width ht hw htI buf p dp z jet χ cχ compact ξ k δ η mₛ kp δp ηp half tol τ ok l u y w b a bg column Y F U₀ wt C₀ V D P fit R Ref E
  have sp : 0≤tol:=by dsimp only [tol];positivity
  have tp : 0≤τ:=add_nonneg (mul_nonneg L.property sp) (abs_nonneg ε)
  apply price ws bs vs ν H hh cw cb cv tail gap j r hr hp h₀ h₁ hPos ht hw htI buf jet χ cχ compact ξ k τ kp tp
  intro x hx
  obtain ⟨wave,jets,br,center,amp⟩:=fit x hx
  exact slots Φ cΦ φ hφ r hr hp t x k (y x) ε δ η mₛ kp δp ηp half eb wave jets br center amp ok

end KS.Stability
