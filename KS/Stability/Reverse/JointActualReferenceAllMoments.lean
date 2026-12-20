import KS.Stability.Reverse.JointReferenceAllMoments
import KS.Stability.Reverse.JointPureTestRegularity
import KS.Stability.Reverse.JointLocalizedPureTest
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Both mixed reference squares of the actual cut column are measured by the same curvature and free traces used by the static comparison. -/
theorem reverse_joint_actual_reference_all_moments {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
    (r : ℝ) (hr : 0<r) {K r₀ r₁ : ℝ} (hK : 0<K)
    (h₀ : 0≤r₀) (h₁ : r₀<r₁) (hPos : 0<1-3*r₁^4/20)
    {t base width : ℝ} (ht : 0<t) (hw : 0<width)
    (htI : ∀ i,t∈Icc (j i).a (j i).b)
    (buf : ∀ i x,x∈Icc base (base+width) → x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
      Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ)))
    {p dp z : CellL2} (jet : CellZeroTraceJet p dp z)
    (l u : ℝ) (lu : l≤u) (χ : ℝ → ℝ) (cχ : ContDiff ℝ 2 χ) (compact : HasCompactSupport χ)
    (ξ : ℝ) (hξ : ξ∈Icc l u) :
    let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t
    let b := fun x => -(Real.log (w x))/2
    let a := deriv b
    let bg := fun x => (∑ i,(j i).observe 0 0 x t) + b x
    let column := fun x => Real.exp (bg x)*((Real.sqrt width)⁻¹*jetRep z ((x-base)/width))
    let Y := fun x => χ x*column x
    let F := fun x => Real.exp (b x)*Y x
    let S := fun x => (deriv (deriv Y) x+(a x)^2*Y x)^2+(2*a x*deriv Y x+deriv a x*Y x)^2+(deriv (deriv Y) x)^2
    let U := fun x => 146*(a x)^4+36*(deriv a x)^2
    let V := fun x => 72*(a x)^2
    let dist := fun x => |x-ξ|
    let E := ∫ x in l..u,(deriv (deriv F) x)^2
    (∫ x in l..u,S x)≤3*(∫ x in l..u,U x)*(F ξ)^2+
      (6*(∫ x in l..u,U x*(dist x)^2)+2*(∫ x in l..u,V x))*(deriv F ξ)^2+
      (6+6*(∫ x in l..u,U x*(dist x)^3)+2*(∫ x in l..u,V x*dist x))*E := by
  intro w b a bg column Y F S U V dist E
  obtain ⟨cy,dz,ac,i₀,i₁,i₂,_⟩ := reverse_joint_flank_canonical_regularity j r hr hK h₀ h₁ hPos jet t base width ht hw htI buf
  obtain ⟨cy',ac',dz',iz',_⟩ := reverse_joint_localized_pure_test column χ l u cy (ac l u) dz i₀ i₁ i₂ cχ compact
  have pos (x : ℝ) : 0<w x := by
    have hb := physicalTwoFlankWeight_bounds φ hφ r hr K h₀ h₁ hPos t x
    exact hb.1.trans_le hb.2.1
  have cw : ContDiff ℝ 2 w := (physicalTwoFlankWeight_space_contDiff φ hφ r hr hK r₀ r₁ ht).of_le (by decide)
  have cb : ContDiff ℝ 2 b := ((cw.log (fun x => (pos x).ne')).neg).div_const 2
  obtain ⟨cf,af,ad,_,iq,_,_⟩ := reverse_joint_pure_test_regularity b Y l u lu cb cy' ac' dz' iz'
  have dd : ∀ᵐ x ∂volume,DifferentiableAt ℝ (deriv F) x := by
    filter_upwards [dz'] with x hx
    simpa only [one_mul] using (derivative2_exp_weight_mul 1 x (cb.differentiable (by decide)) (cy'.differentiable (by decide)) (cb.differentiable_deriv_two x) hx).differentiableAt
  have W (x : ℝ) : (Real.exp (-b x))^2≤1 := by
    rw [sq,←Real.exp_add,show -b x+ -b x=Real.log (w x) by dsimp only [b]; ring,Real.exp_log (pos x)]
    exact (physicalTwoFlankWeight_bounds φ hφ r hr K h₀ h₁ hPos t x).2.2
  have idY : (fun x => Real.exp (-b x)*F x)=Y := by
    funext x
    change Real.exp (-b x)*(Real.exp (b x)*Y x)=_
    rw [←mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
  have H := reverse_joint_reference_all_moments b F hξ cb (cf.differentiable (by decide)) dd W af ad iq
  dsimp only at H
  rw [idY] at H
  have idPt (x : ℝ) : Real.exp (-b x)*F x=Y x := congrFun idY x
  simpa only [idPt] using H
end KS.Stability


