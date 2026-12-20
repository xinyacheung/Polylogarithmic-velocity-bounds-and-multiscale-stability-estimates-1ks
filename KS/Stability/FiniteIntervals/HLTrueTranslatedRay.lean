import KS.Stability.FiniteIntervals.ProtectedHLSlowHeight
import KS.Stability.PhysicalSpace.ActualNormalizedCutoffFourier
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Each translation of the actual finite minimizing straight segment
obeys the completed-square identity on its original positive time window. -/
theorem finite_HL_true_translated_ray (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p s x₀ r L a τ x v : ℝ) (hL : 0<L) (hτ : a<τ) (hs : 0<s+r^4*(L*a)) :
    let U := finiteProtectedHLSlowVelocity φ hφ p s x₀ r L τ
    HasDerivAt (fun t => finiteProtectedHLSlowHeight φ hφ p s x₀ r L t (x+v*(t-τ)))
      (v^2/2-(U x-v)^2/2-(L^3)⁻¹*iteratedDeriv 3 U x-(r^2/L)*deriv U x) τ := by
  intro U
  have pos (t : ℝ) (h : a<t) : 0<s+r^4*(L*t) := by
    apply hs.trans_le
    gcongr
  let pair := fun z : ℝ × ℝ =>
    (s+r^4*(L*z.1), x₀+r*(L*z.2)+p*((s+r^4*(L*z.1))-s))
  have cp : Continuous pair := by dsimp [pair]; fun_prop
  have hp : MapsTo pair (Ioi a ×ˢ (univ : Set ℝ)) (Ioi 0 ×ˢ (univ : Set ℝ)) :=
    fun z hz => ⟨pos z.1 hz.1,mem_univ _⟩
  have hc := (physicalKS_slope_joint_jet φ hφ 0 (by decide)).comp cp.continuousOn hp
  have cq : ContinuousOn (Function.uncurry (finiteProtectedHLSlowVelocity φ hφ p s x₀ r L))
      (Ioi a ×ˢ (univ : Set ℝ)) := by
    simp only [iteratedDeriv_zero] at hc
    change ContinuousOn (fun z : ℝ × ℝ => r^3*(physicalKSHeightSlope φ hφ (pair z).1 (pair z).2-p)) _
    exact continuousOn_const.mul (hc.sub continuousOn_const)
  have ht := hasDerivAt_finiteProtectedHLSlowHeight_time φ hφ (p := p) (x₀ := x₀) hL (pos τ hτ) x
  have H := hasDerivAt_on_affine_spatial_path hτ ht
    (fun t h y => hasDerivAt_finiteProtectedHLSlowHeight_space φ hφ hL (pos t h) y) cq (p := v)
  apply H.congr_deriv
  dsimp only [U]
  ring
end KS.Stability