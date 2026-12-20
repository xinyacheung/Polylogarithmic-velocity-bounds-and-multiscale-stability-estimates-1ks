import KS.Stability.Reverse.JointPerturbedStaticCoreGap
import KS.Stability.Reverse.JointActualFrozenCoefficients
import KS.Stability.Reverse.JointLocalizedPureTest
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- On the real free-ended subcore inside a receiving cell, compare the actual
frozen reference with the full-line normalized wave certificate. -/
theorem reverse_joint_actual_frozen_core_gap {κ C : ℝ} (hk : 0<κ) (cp : 0≤C) :
    ∃ B : ℝ,0≤B ∧ ∀ (wₛ bₛ vₛ : ℝ → ℝ) (ν H : ℝ),1≤H →
    Continuous wₛ → Continuous bₛ → Continuous vₛ →
    (∀ x,H≤|x| → |bₛ x|≤C*Real.exp (-κ*|x|) ∧ |vₛ x|≤C*Real.exp (-κ*|x|)) →
    (∀ (G : ℝ → ℝ),ContDiff ℝ 1 G → (∀ l u,AbsolutelyContinuousOnInterval (deriv G) l u) →
      Integrable (fun x => (deriv (deriv G) x)^2) →
      ν*((G 0)^2+(deriv G 0)^2+(∫ x,(deriv (deriv G) x)^2))≤
        ∫ x,wₛ x*(deriv (deriv G) x)^2+bₛ x*(deriv G x)^2+vₛ x*(G x)^2) →
    ∀ {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
    (r : ℝ) (hr : 0<r) {K r₀ r₁ : ℝ} (hK : 0<K)
    (h₀ : 0≤r₀) (h₁ : r₀<r₁) (hPos : 0<1-3*r₁^4/20)
    {t base width : ℝ} (ht : 0<t) (hw : 0<width)
    (htI : ∀ i,t∈Icc (j i).a (j i).b)
    (buf : ∀ i x,x∈Icc base (base+width) → x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
      Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ)))
    {p dp z : CellL2} (jet : CellZeroTraceJet p dp z)
    (χ : ℝ → ℝ) (cχ : ContDiff ℝ 2 χ) (compact : HasCompactSupport χ)
    (ξ k δ : ℝ),0<k → 0≤δ →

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
    let D := fun x => -(w x+2*(iteratedDeriv 2 w x-C₀.spatialError x))
    let P := fun x => (V x-C₀.pressureError x)/2
    (∀ x∈Icc l u,|w x-wₛ (y x)|≤δ ∧ |D x-k^2*bₛ (y x)|≤δ*k^2 ∧ |P x-k^4*vₛ (y x)|≤δ*k^4) →
    let R := fun x => 2*C₀.spatialError x*(deriv F x)^2-C₀.pressureError x*(F x)^2/2
    let Ref := fun x => -w x*(deriv (deriv F) x)^2+(w x+2*iteratedDeriv 2 w x)*(deriv F x)^2-V x*(F x)^2/2-R x
    let E := ∫ x in l..u,(deriv (deriv F) x)^2
    (∫ x in l..u,Ref x)≤ -(ν-B*Real.exp (-(κ/2)*H)-17*H^4*δ)*(k^3*(F ξ)^2+k*(deriv F ξ)^2+E) := by
  obtain ⟨B,hB,T⟩ := reverse_joint_perturbed_static_core_gap hk cp
  refine ⟨B,hB,?_⟩
  intro ws bs vs ν H hH cws cbs cvs tail gap n φ hφ j r hr K r₀ r₁ hK h₀ h₁ hPos t base width ht hw htI buf p dp z jet χ cχ compact ξ k δ kp de l u y w b a bg column Y F U₀ wt C₀ V D P close R Ref E
  obtain ⟨cy,dz,ac,i₀,i₁,i₂,_⟩ := reverse_joint_flank_canonical_regularity j r hr hK h₀ h₁ hPos jet t base width ht hw htI buf
  obtain ⟨cy',ac',dz',iz',_⟩ := reverse_joint_localized_pure_test column χ l u cy (ac l u) dz i₀ i₁ i₂ cχ compact
  have lu : l≤u := by dsimp only [l,u]; linarith only [div_nonneg (zero_le_one.trans hH) kp.le]
  have pos (x : ℝ) : 0<w x := by have h := physicalTwoFlankWeight_bounds φ hφ r hr K h₀ h₁ hPos t x; exact h.1.trans_le h.2.1
  have cw : ContDiff ℝ 2 w := (physicalTwoFlankWeight_space_contDiff φ hφ r hr hK r₀ r₁ ht).of_le (by decide)
  have cb : ContDiff ℝ 2 b := ((cw.log (fun x => (pos x).ne')).neg).div_const 2
  obtain ⟨cf,af,ad,_,iq,_,_⟩ := reverse_joint_pure_test_regularity b Y l u lu cb cy' ac' dz' iz'
  obtain ⟨mW,mD,mP,eq⟩ := reverse_joint_actual_frozen_coefficients φ hφ r hr hK r₀ r₁ ht
  have bound := T ws bs vs ν H (zero_le_one.trans hH) cws cbs cvs tail gap ξ k δ kp de hH F cf ad iq w D P mW.measurable mD.measurable mP.measurable close
  let Q := fun x => w x*(deriv (deriv F) x)^2+D x*(deriv F x)^2+P x*(F x)^2
  have e : Ref=fun x => -Q x := funext (fun x => eq x (F x) (deriv F x) (deriv (deriv F) x))
  rw [e,intervalIntegral.integral_neg]
  change _≤∫ x in l..u,Q x at bound
  dsimp only [E] at *
  linarith only [bound]
end KS.Stability
