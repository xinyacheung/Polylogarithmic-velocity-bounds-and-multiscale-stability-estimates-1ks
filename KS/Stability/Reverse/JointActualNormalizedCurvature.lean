import KS.Stability.Reverse.JointNormalizedCoreForm
import KS.Stability.Reverse.JointGalileanCoreAbsorption
open Set Filter MeasureTheory
open scoped Topology
namespace KS.Stability

/-- On the plateau, the curvature of the physical height-slope discrepancy,
cut off as in the actual background shape budget, is exactly k^9 times its
normalized curvature energy. The midpoint, scale and phase stay fixed. -/
theorem reverse_joint_actual_normalized_curvature {φ : H1} {hφ}
    (t k ξ m H : ℝ) (kp : 0<k) (hp : 0≤H) (Φ ψ : ℝ → ℝ) :
    let U := physicalKSHeightSlope φ hφ t
    let V := fun x => U x-m-k^3*Φ (k*(x-ξ))
    let l := ξ-H/k
    let u := ξ+H/k
    let f := fun y => (U (ξ+k⁻¹*y)-m)/k^3-Φ y
    (∀ x∈Ioo l u,ψ x=1) →
    k^9*(∫ y in (-H)..H,(deriv (deriv f) y)^2) =
      ∫ x in l..u,(deriv (deriv (ψ*V)) x)^2 := by
  intro U V l u f flat
  let G := fun y => V (ξ+k⁻¹*y)
  have fG : f=fun y => (k^3)⁻¹*G y := by
    funext y
    dsimp only [f,G,V]
    rw [show k*(ξ+k⁻¹*y-ξ)=y by field_simp; ring]
    field_simp
  have d2 : deriv (deriv f)=fun y => (k^3)⁻¹*deriv (deriv G) y := by
    have first : deriv f=fun y => (k^3)⁻¹*deriv G y := by
      rw [fG]; funext z; rw [deriv_const_mul_field]
    rw [first]; funext z; rw [deriv_const_mul_field]
  have scal := (reverse_joint_normalized_core_form V (fun _ => 1) (fun _ => 0) (fun _ => 0) k ξ H kp).1
  change k^3*(∫ y in (-H)..H,1*(deriv (deriv G) y)^2+0*(deriv G y)^2+0*(G y)^2)=_ at scal
  simp only [one_mul,zero_mul,mul_zero,add_zero] at scal
  have eq : EqOn (ψ*V) V (Ioo l u) := fun x hx => by simp [flat x hx]
  have le : l≤u := by dsimp only [l,u]; linarith only [div_nonneg hp kp.le]
  have cut : (∫ x in l..u,(deriv (deriv (ψ*V)) x)^2)=(∫ x in l..u,(deriv (deriv V) x)^2) := by
    apply intervalIntegral.integral_congr_Ioo_of_le le
    intro x hx
    have d := (eq.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx)).iteratedDeriv_eq 2
    simpa [iteratedDeriv_succ,iteratedDeriv_zero] using congrArg (fun z : ℝ => z^2) d
  rw [cut,d2]
  simp only [mul_pow,intervalIntegral.integral_const_mul]
  change _=(∫ x in (ξ-H/k)..(ξ+H/k),(deriv (deriv V) x)^2)
  rw [←scal]
  field_simp
end KS.Stability

