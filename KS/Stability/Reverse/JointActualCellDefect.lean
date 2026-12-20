import KS.Stability.Reverse.JointPureReferenceDefect
import KS.Stability.Reverse.JointLocalizedPureTest
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Q4 on the canonical H² trajectory cut by an actual IMS weight.
The model cell may cross a clamped physical wall and is tested with
the same extension appearing in the endpoint evolution. -/
theorem reverse_joint_actual_cell_defect {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
    (r : ℝ) (hr : 0<r) {K r₀ r₁ : ℝ} (hK : 0<K)
    (h₀ : 0≤r₀) (h₁ : r₀<r₁) (hPos : 0<1-3*r₁^4/20)
    {t base width : ℝ} (ht : 0<t) (hw : 0<width)
    (htI : ∀ i,t∈Icc (j i).a (j i).b)
    (buf : ∀ i x,x∈Icc base (base+width) → x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
      Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ)))
    {p dp z : CellL2} (jet : CellZeroTraceJet p dp z)
    (l u : ℝ) (lu : l≤u) (χ : ℝ → ℝ) (cχ : ContDiff ℝ 2 χ) (compact : HasCompactSupport χ)
    (edge : ∀ x,x=l ∨ x=u → (x≤base ∨ base+width≤x) ∨ (χ x=0 ∧ deriv χ x=0)) :
    let bg := fun x => (∑ i,(j i).observe 0 0 x t) + (-(Real.log (physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t x))/2)
    let column := fun x => Real.exp (bg x)*((Real.sqrt width)⁻¹*jetRep z ((x-base)/width))
    let Y := fun x => χ x*column x
    let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t
    let U := physicalKSHeightSlope φ hφ t
    let wt := fun x => deriv (fun s => physicalTwoFlankWeight φ hφ r hr K r₀ r₁ s x) t
    let b := fun x => -(Real.log (w x))/2
    let a := deriv b
    let F := fun x => Real.exp (b x)*Y x
    let m := fun x => deriv U x/2+(wt x+U x*deriv w x)/(2*w x)
    let Pure := fun x => -(deriv (deriv Y) x+(a x)^2*Y x)^2+
      (2*a x*deriv Y x+deriv a x*Y x)^2+(deriv Y x)^2-(a x*Y x)^2+m x*(Y x)^2
    let C := physicalFlankReferenceCoefficients φ hφ r hr K r₀ r₁ t
    let V := fun x => iteratedDeriv 4 w x+iteratedDeriv 2 w x-deriv (w*U) x-wt x
    let R := fun x => 2*C.spatialError x*(deriv F x)^2-C.pressureError x*(F x)^2/2
    let Ref := fun x => -w x*(deriv (deriv F) x)^2+
      (w x+2*iteratedDeriv 2 w x)*(deriv F x)^2-V x*(F x)^2/2-R x
    (∫ x in l..u,Pure x)-(∫ x in l..u,Ref x)=∫ x in l..u,R x := by
  intro bg column Y w U wt b a F m Pure C V R Ref
  obtain ⟨cy,dz,ac,i₀,i₁,i₂,wall⟩ := reverse_joint_flank_canonical_regularity j r hr hK h₀ h₁ hPos jet t base width ht hw htI buf
  obtain ⟨cy',ac',dz',iz',zero⟩ := reverse_joint_localized_pure_test column χ l u cy (ac l u) dz i₀ i₁ i₂ cχ compact
  have ends (x : ℝ) (hx : x=l ∨ x=u) : Y x=0 ∧ deriv Y x=0 :=
    zero x ((edge x hx).imp (wall x) id)
  have zl := ends l (Or.inl rfl)
  have zu := ends u (Or.inr rfl)
  exact reverse_joint_pure_reference_defect φ hφ r hr hK h₀ h₁ hPos ht l u lu Y cy' ac' dz' iz' zl.1 zu.1 zl.2 zu.2

end KS.Stability