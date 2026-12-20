import KS.Stability.FiniteIntervals.ProtectedHLSlowEntropySource
import KS.Stability.FiniteIntervals.GalileanDeepPast
import KS.Stability.Estimates.NormalizedPhysicalJetScaling

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

/-- The actual height in the same natural and long-window coordinates.
Only a fixed gauge constant may later be subtracted. -/
noncomputable def finiteProtectedHLSlowHeight (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p s x₀ r L τ x : ℝ) : ℝ :=
  (r^2/L)*physicalKSGalileanHeight φ hφ p s (s+r^4*(L*τ)) (x₀+r*(L*x))

theorem hasDerivAt_finiteProtectedHLSlowHeight_space (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) {p s x₀ r L τ : ℝ}
    (hL : 0<L) (ht : 0<s+r^4*(L*τ)) (x : ℝ) :
    HasDerivAt (finiteProtectedHLSlowHeight φ hφ p s x₀ r L τ)
      (finiteProtectedHLSlowVelocity φ hφ p s x₀ r L τ x) x := by
  have hmap := ((((hasDerivAt_id x).const_mul L).const_mul r).const_add x₀)
  have hh := ((hasDerivAt_physicalKSGalileanHeight_space φ hφ p s
    (s+r^4*(L*τ)) (x₀+r*(L*x)) ht).comp x hmap).const_mul (r^2/L)
  convert hh using 1
  · funext y
    simp only [finiteProtectedHLSlowHeight,Function.comp_apply,id_eq]
  · simp only [finiteProtectedHLSlowVelocity,physicalKSNormalizedVelocity]
    field_simp [hL.ne']

theorem finiteProtectedHLSlowHeight_linear_residual (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) {p s x₀ r L τ : ℝ}
    (hL : 0<L) (ht : 0<s+r^4*(L*τ)) (x : ℝ) :
    let U := finiteProtectedHLSlowVelocity φ hφ p s x₀ r L τ;
    -(L^3)⁻¹*iteratedDeriv 3 U x-(r^2/L)*deriv U x=
      r^6*physicalKSHeightLinearTerm φ hφ (s+r^4*(L*τ))
        (x₀+r*(L*x)+p*((s+r^4*(L*τ))-s)) := by
  dsimp only
  let V := physicalKSNormalizedVelocity φ hφ p s x₀ r (L*τ)
  let U := finiteProtectedHLSlowVelocity φ hφ p s x₀ r L τ
  have hc : ContDiff ℝ 4 V := physicalKSNormalizedVelocity_space_smooth φ hφ ht
  have hd (j : ℕ) (hj₀ : 0<j) (hj : j≤4) :
      iteratedDeriv j U x=L^j*r^(j+3)*
        iteratedDeriv j (physicalKSHeightSlope φ hφ (s+r^4*(L*τ)))
          (x₀+r*(L*x)+p*((s+r^4*(L*τ))-s)) := by
    have hscale := congrFun (iteratedDeriv_comp_const_mul
      (hc.of_le (show (j : ℕ∞ω)≤4 by exact_mod_cast hj)) L) x
    change iteratedDeriv j U x=L^j*iteratedDeriv j V (L*x) at hscale
    rw [hscale]
    have hreal := physicalKS_normalized_positive_jet_scaling φ hφ
      (p := p) (x₀ := x₀) ht j hj₀ hj (L*x)
    change iteratedDeriv j V (L*x)=_ at hreal
    rw [hreal]
    ring
  change -(L^3)⁻¹*iteratedDeriv 3 U x-(r^2/L)*deriv U x=_
  rw [←iteratedDeriv_one (f := U),hd 3 (by decide) (by decide),
    hd 1 (by decide) (by decide),iteratedDeriv_one,
    physicalKS_height_linear_term_velocity φ hφ ht]
  field_simp [hL.ne']; ring

/-- True HJ equation, with exactly the same u and the same nu/eta as
the entropy source. This closes the physical-height/source interface. -/
theorem hasDerivAt_finiteProtectedHLSlowHeight_time (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) {p s x₀ r L τ : ℝ}
    (hL : 0<L) (ht : 0<s+r^4*(L*τ)) (x : ℝ) :
    let U := finiteProtectedHLSlowVelocity φ hφ p s x₀ r L τ
    HasDerivAt (fun z => finiteProtectedHLSlowHeight φ hφ p s x₀ r L z x)
      (-(U x)^2/2-(L^3)⁻¹*iteratedDeriv 3 U x-(r^2/L)*deriv U x) τ := by
  dsimp only
  have hmap := ((((hasDerivAt_id τ).const_mul L).const_mul (r^4)).const_add s)
  have hh := ((hasDerivAt_physicalKSGalileanHeight_time φ hφ p s ht
    (x₀+r*(L*x))).comp τ hmap).const_mul (r^2/L)
  have he := finiteProtectedHLSlowHeight_linear_residual φ hφ
    (p := p) (x₀ := x₀) hL ht x
  convert hh using 1
  · funext z
    simp only [finiteProtectedHLSlowHeight,Function.comp_apply,id_eq]
  · have hh' := he
    dsimp only at hh'
    rw [show -(finiteProtectedHLSlowVelocity φ hφ p s x₀ r L τ x)^2/2-
      (L^3)⁻¹*iteratedDeriv 3 (finiteProtectedHLSlowVelocity φ hφ p s x₀ r L τ) x-
      (r^2/L)*deriv (finiteProtectedHLSlowVelocity φ hφ p s x₀ r L τ) x=
      -(finiteProtectedHLSlowVelocity φ hφ p s x₀ r L τ x)^2/2+
      (-(L^3)⁻¹*iteratedDeriv 3 (finiteProtectedHLSlowVelocity φ hφ p s x₀ r L τ) x-
      (r^2/L)*deriv (finiteProtectedHLSlowVelocity φ hφ p s x₀ r L τ) x) by ring,hh']
    simp only [finiteProtectedHLSlowVelocity,physicalKSNormalizedVelocity]
    field_simp [hL.ne']; ring


end KS.Stability
