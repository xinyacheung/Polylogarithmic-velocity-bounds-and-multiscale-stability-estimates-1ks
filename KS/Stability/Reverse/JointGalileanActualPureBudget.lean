import KS.Stability.Reverse.JointActualCellDefect
import KS.Stability.Reverse.JointGalileanPureUniformBudget
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
theorem reverse_joint_galilean_actual_pure_budget {r₀ r₁ C_U : ℝ}
    (h₀ : 0≤r₀) (h₁ : r₀<r₁) (hPos : 0<1-3*r₁^4/20) (hU₀ : 0≤C_U)
    (d η : ℝ) (hd : 0<d) (hη : 0<η) :
    ∃ m₀ B : ℝ,1≤m₀ ∧ 0≤B ∧
      ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (M c : ℝ) (hM : 1≤M),m₀≤M → 0≤c →
      ∀ {t : ℝ},0<t → ∀ (l u speed : ℝ),l≤u →
      let r := M^(-1/3+d)
      let hr := Real.rpow_pos_of_pos (zero_lt_one.trans_le hM) (-1/3+d)
      let K := M^(1-c)
      let C := physicalFlankReferenceCoefficients φ hφ r hr K r₀ r₁ t
      let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t
      (∀ x∈Icc l u,|C.velocity x-speed|≤M) →
      (∀ x∈Icc l u,∀ y,r⁻¹*(x-y)∈Icc (1:ℝ) 2 → |C.velocity y-speed|≤M) →
      (∀ x∈Icc l u,∀ y,(-r)⁻¹*(x-y)∈Icc (1:ℝ) 2 → |C.velocity y-speed|≤M) →
      (∀ x∈Icc l u,∀ n,1≤n → n≤4 → |iteratedDeriv n C.velocity x|≤C_U*M^(1+(n:ℝ)/3)) →
      ∀ {n : ℕ} (j : Fin n → PhysicalFiniteHeightLayer φ hφ) {base width : ℝ} (_hw : 0<width)
    (_htI : ∀ i,t∈Icc (j i).a (j i).b)
    (_buf : ∀ i x,x∈Icc base (base+width) → x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
      Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ)))
    {p dp z : CellL2} (_jet : CellZeroTraceJet p dp z)
    (χ : ℝ → ℝ) (_cχ : ContDiff ℝ 2 χ) (_compact : HasCompactSupport χ)
    (_edge : ∀ x,x=l ∨ x=u → (x≤base ∨ base+width≤x) ∨ (χ x=0 ∧ deriv χ x=0)),
    let bg := fun x => (∑ i,(j i).observe 0 0 x t) + (-(Real.log (physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t x))/2)
    let column := fun x => Real.exp (bg x)*((Real.sqrt width)⁻¹*jetRep z ((x-base)/width))
    let Y := fun x => χ x*column x
    let U := physicalKSHeightSlope φ hφ t
    let wt := fun x => deriv (fun s => physicalTwoFlankWeight φ hφ r hr K r₀ r₁ s x) t
    let b := fun x => -(Real.log (w x))/2
    let a := deriv b
    let F := fun x => Real.exp (b x)*Y x
    let m := fun x => deriv U x/2+(wt x+U x*deriv w x)/(2*w x)
    let Pure := fun x => -(deriv (deriv Y) x+(a x)^2*Y x)^2+
      (2*a x*deriv Y x+deriv a x*Y x)^2+(deriv Y x)^2-(a x*Y x)^2+m x*(Y x)^2
    let V := fun x => iteratedDeriv 4 w x+iteratedDeriv 2 w x-deriv (w*U) x-wt x
    let R := fun x => 2*C.spatialError x*(deriv F x)^2-C.pressureError x*(F x)^2/2
    let Ref := fun x => -w x*(deriv (deriv F) x)^2+
      (w x+2*iteratedDeriv 2 w x)*(deriv F x)^2-V x*(F x)^2/2-R x
    (∫ x in l..u,Pure x) ≤ (∫ x in l..u,Ref x) +
      (η*(∫ x in l..u,(deriv (deriv F) x)^2)+B*M^(4/3+4*c-d)*(∫ x in l..u,(Y x)^2)) := by
  obtain ⟨m₀,B,m₀p,Bp,budget⟩ := reverse_joint_galilean_pure_uniform_budget h₀ h₁ hPos hU₀ d η hd hη
  refine ⟨m₀,B,m₀p,Bp,?_⟩
  intro φ hφ M c hM large hc t ht l u speed lu r hr K C w center left right jets n j base width hw htI buf p dp z jet χ cχ compact edge
    bg column Y U wt b a F m Pure V R Ref
  have Kp : 0<K := Real.rpow_pos_of_pos (zero_lt_one.trans_le hM) _
  obtain ⟨cy,dz,ac,i₀,i₁,i₂,wall⟩ := reverse_joint_flank_canonical_regularity j r hr Kp h₀ h₁ hPos jet t base width ht hw htI buf
  obtain ⟨cy',ac',dz',iz',zero⟩ := reverse_joint_localized_pure_test column χ l u cy (ac l u) dz i₀ i₁ i₂ cχ compact
  have ends (x : ℝ) (hx : x=l ∨ x=u) : Y x=0 ∧ deriv Y x=0 :=
    zero x ((edge x hx).imp (wall x) id)
  have D := reverse_joint_actual_cell_defect j r hr Kp h₀ h₁ hPos ht hw htI buf jet l u lu χ cχ compact edge
  change (∫ x in l..u,Pure x)-(∫ x in l..u,Ref x)=∫ x in l..u,R x at D
  have E := budget φ hφ M c hM large hc ht l u speed lu center left right jets Y cy' ac' dz' iz' (ends l (Or.inl rfl)).1 (ends u (Or.inr rfl)).1
  change (∫ x in l..u,R x) ≤ η*(∫ x in l..u,(deriv (deriv F) x)^2)+B*M^(4/3+4*c-d)*(∫ x in l..u,(Y x)^2) at E
  linarith only [D,E]

end KS.Stability


