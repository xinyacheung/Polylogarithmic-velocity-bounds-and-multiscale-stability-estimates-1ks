import KS.Stability.Localization.HyperbolicActualScale
import KS.Stability.FiniteIntervals.HLJointSlowJet
open Set MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Actual natural field and its first two jets under hyperbolic re-entry.
The physical Galilean speed, epoch and center are identical on both sides. -/
theorem local_hyperbolic_field (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {p epoch x₀ ρ B : ℝ} (bp : 0<B) :
    let r := ρ*B^(1/6:ℝ)
    let L := B^(5/6:ℝ)
    let u := physicalKSNormalizedVelocity φ hφ p epoch x₀ ρ
    let w := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
    (∀ t y,w t y=B^(1/2:ℝ)*u (B^(3/2:ℝ)*t) (B*y)) ∧
    ∀ t,0<epoch+ρ^4*(B^(3/2:ℝ)*t) → ∀ y,iteratedDeriv 2 (w t) y=
      B^(1/2:ℝ)*B^2*iteratedDeriv 2 (u (B^(3/2:ℝ)*t)) (B*y) := by
  intro r L u w
  obtain ⟨cube,space,time,_,_,_⟩ := local_hyperbolic_actual_scale (ρ:=ρ) bp
  change r^3=ρ^3*B^(1/2:ℝ) at cube
  change r*L=ρ*B at space
  change r^4*L=ρ^4*B^(3/2:ℝ) at time
  have E (t y : ℝ) : w t y=B^(1/2:ℝ)*u (B^(3/2:ℝ)*t) (B*y) := by
    change r^3*physicalKSGalileanVelocity φ hφ p epoch (epoch+r^4*(L*t)) (x₀+r*(L*y))=
      B^(1/2:ℝ)*(ρ^3*physicalKSGalileanVelocity φ hφ p epoch (epoch+ρ^4*(B^(3/2:ℝ)*t)) (x₀+ρ*(B*y)))
    rw [←mul_assoc (r^4),time,←mul_assoc r L y,space,cube]
    rw [mul_assoc (ρ^4),mul_assoc ρ B y]; ring
  refine ⟨E,?_⟩
  intro t ht y
  let v := u (B^(3/2:ℝ)*t)
  have hc : ContDiff ℝ 4 v := physicalKSNormalizedVelocity_space_smooth φ hφ ht
  have scale := congrFun (iteratedDeriv_comp_const_mul (hc.of_le (show (2:ℕ∞ω)≤4 by norm_num)) B) y
  have same : w t=(fun y => B^(1/2:ℝ)*v (B*y)) := funext (E t)
  rw [same,iteratedDeriv_const_mul_field]
  change B^(1/2:ℝ)*iteratedDeriv 2 (fun z => v (B*z)) y=_
  rw [scale]; ring
end KS.Stability