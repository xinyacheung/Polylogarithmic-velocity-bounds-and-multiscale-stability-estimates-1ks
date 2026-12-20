import KS.Stability.Reverse.JointActualRankRefund
import KS.Stability.Reverse.JointBackgroundPhysicalRank
open Set MeasureTheory
namespace KS.Stability

/-- The actual cutoff background pays the full unweighted wave potential
and retains γ times its curvature; the only loss is the physical rank
defect at the actual minimizing phase. -/
theorem reverse_joint_actual_background_rank_payment {φ : H1} {hφ}
    {t k ξ m A L Z γ : ℝ} (ht : 0<t) (kp : 0<k) (ap : 0≤A) (lp : 0<L) (zp : 0≤Z)
    (Φ ψ : ℝ→ℝ) (cf : ContDiff ℝ 1 Φ) (cw : Continuous ψ)
    (ck : HasCompactSupport ψ) (pp : ∀ x,0≤ψ x)
    (cap : ∀ y,|Φ y|≤Z ∧ |deriv Φ y|≤Z)
    (i0 : Integrable (fun x => |deriv Φ x|)) (i1 : Integrable (fun x => |x| *|deriv Φ x|))
    (i2 : Integrable (fun x => |x|^2*|deriv Φ x|)) :
    let U := physicalKSHeightSlope φ hφ t
    let S := fun Y x => m+k^3*Φ (k*(x-Y))
    let P := fun Y => ∫ x,ψ x^2*(U x-S Y x)^2
    let w := fun y => ψ (ξ+k⁻¹*y)
    let g := fun x => ψ x*(U x-S ξ x)
    let f := fun y => g (ξ+k⁻¹*y)
    let M := (∫ x,|deriv Φ x|)+(∫ x,|x| *|deriv Φ x|)+(∫ x,|x|^2*|deriv Φ x|)
    (∀ Y,P ξ≤P Y) → (∀ y, |w y-w 0|≤L*|y|) → (∀ x,ψ x≠0 → |U x-S ξ x|≤A) →
    γ*(∫ y,(deriv (deriv f) y)^2)≤(∫ y,(deriv (deriv f) y)^2)+
      (∫ y,deriv Φ y*(f y)^2)/2+(∫ y,deriv Φ y*f y)^2/4 →
    γ*(∫ x,(deriv (deriv g) x)^2)≤(∫ x,(deriv (deriv g) x)^2)+
      (∫ x,deriv (S ξ) x*(g x)^2)/2+k^3/4*(A*L*M)^2 := by
  intro U S P w g f M min lip amp trueRank
  have E := reverse_joint_background_physical_rank Φ g cf (k:=k) (ξ:=ξ) (m:=m) kp trueRank
  have R := (reverse_joint_actual_rank_refund (φ:=φ) (hφ:=hφ) (k:=k) (ξ:=ξ) (m:=m)
    ht kp ap lp zp Φ ψ cf cw ck pp cap i0 i1 i2 min lip amp).2
  have eq : (∫ x,deriv (S ξ) x*g x)=(∫ x,ψ x*(U x-S ξ x)*deriv (S ξ) x) := by
    apply integral_congr_ae; exact Filter.Eventually.of_forall (fun x => mul_comm _ _)
  change γ*(∫ x,(deriv (deriv g) x)^2)≤(∫ x,(deriv (deriv g) x)^2)+
    (∫ x,deriv (S ξ) x*(g x)^2)/2+(∫ x,deriv (S ξ) x*g x)^2/(4*k^3) at E
  rw [eq] at E
  exact E.trans (add_le_add le_rfl R)
end KS.Stability
