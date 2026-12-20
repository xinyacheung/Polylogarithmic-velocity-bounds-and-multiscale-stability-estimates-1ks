import KS.Stability.Reverse.JointLocalPhaseMoments
import KS.Stability.Reverse.JointLocalCurvaturePhaseCore
import KS.Stability.Reverse.JointActualNormalizedPhase
import KS.Stability.Reverse.JointActualNormalizedCurvature
import KS.Stability.Reverse.JointNormalizedShapeJetIdentity
open Set Filter MeasureTheory
open scoped Topology
namespace KS.Stability

/-- At the phase selected by the original physical least-squares objective,
both affine slots of the normalized mismatch are recovered from the true
curvature cost. The amplitude is required only on the footprint sampled
by this cutoff and on its plateau. -/
theorem reverse_joint_local_actual_phase_fit {φ : H1} {hφ} {t k ξ m θ C T Z : ℝ}
    (ht : 0<t) (kp : 0<k) (tp : 0<θ) (t1 : θ≤1) (cp : 0≤C)
    (Φ χ ψ : ℝ → ℝ) (cf : ContDiff ℝ 6 Φ) (cw : Continuous χ)
    (compact : HasCompactSupport χ) (range : ∀ x,χ x∈Icc (0:ℝ) 1) (zp : 0≤Z)
    (cap : ∀ y,|Φ y|≤Z ∧ |deriv Φ y|≤Z)
    (dI : Integrable (deriv Φ)) (mI : Integrable (fun x => |x| *|deriv Φ x|))
    (left : Tendsto Φ atBot (𝓝 1)) (right : Tendsto Φ atTop (𝓝 (-1))) :
    let U := physicalKSHeightSlope φ hφ t
    let V := fun x => U x-m-k^3*Φ (k*(x-ξ))
    let P := fun Y => ∫ x,χ x*(U x-m-k^3*Φ (k*(x-Y)))^2
    let loc := fun y => ξ+k⁻¹*y
    let L := θ⁻¹^2
    let f := fun y => (U (loc y)-m)/k^3-Φ y
    (∀ Y,P ξ≤P Y) → (∀ y, |y|≤L → χ (loc y)=1) →
    (∀ x∈Ioo (ξ-L/k) (ξ+L/k), ψ x=1) →
    (∀ y, |y|≤L ∨ χ (loc y)≠0 → |U (loc y)-m|/k^3+Z≤C/θ) →
    (∫ x in {x : ℝ | L < |x|}, |deriv Φ x|)≤min 1 (T*θ^2) →
    (∫ x in (ξ-L/k)..(ξ+L/k),(deriv (deriv (ψ*V)) x)^2)≤k^9*(C^2*θ^30) →
    ∀ y∈Icc (-L) L, |deriv f y|≤3*C*θ ∧
      |f y|≤C*θ*(3*(∫ x,|x| *|deriv Φ x|)+2*T+3*|y|) := by
  intro U V P loc L f min flat cut amp tail cost
  let w := fun y => χ (loc y)*deriv Φ y
  have lp : 0≤L := by dsimp [L]; positivity
  have lc : Continuous loc := continuous_const.add (continuous_const.mul continuous_id)
  obtain ⟨iw,den,im,wm,wt⟩ := reverse_joint_local_phase_moments Φ (fun y => χ (loc y))
    (cf.differentiable (by decide)) dI mI left right (cw.comp lc).measurable (fun y => range _) flat tail
  have orth := reverse_joint_actual_normalized_phase (φ:=φ) (hφ:=hφ) (ξ:=ξ) (m:=m)
    ht kp Φ χ (cf.of_le (by norm_num)) cw compact zp cap min
  have E := reverse_joint_actual_normalized_curvature (φ:=φ) (hφ:=hφ) t k ξ m L kp lp Φ ψ cut
  have ec : (∫ x in (-L)..L,(deriv (deriv f) x)^2)≤C^2*θ^30 :=
    (le_of_mul_le_mul_left ((le_of_eq E).trans cost) (pow_pos kp 9))
  have cf' := (reverse_joint_normalized_shape_jet_identity (φ:=φ) (hφ:=hφ) (k:=k)
    (ξ:=ξ) (m:=m) ht kp 6 (by decide) Φ cf).1
  have h := reverse_joint_local_curvature_phase_core f w (cf'.of_le (by norm_num))
    tp t1 cp iw im orth den (fun y hy => by
      have hy' : |y|≤L ∨ χ (loc y)≠0 := hy.imp_right (fun h => left_ne_zero_of_mul h)
      have bound := abs_sub ((U (loc y)-m)/k^3) (Φ y)
      rw [abs_div,abs_of_pos (pow_pos kp 3)] at bound
      exact bound.trans ((add_le_add le_rfl (cap y).1).trans (amp y hy'))) wt ec
  intro y hy
  obtain ⟨sl,v⟩ := h y hy
  refine ⟨sl,v.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg cp tp.le)
  linarith only [wm]
end KS.Stability
