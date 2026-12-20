import KS.Stability.FiniteIntervals.ProtectedHLEntropySource

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

/-- Hyperbolic long-window rescaling of the same actual natural solution. -/
noncomputable def finiteProtectedHLSlowVelocity (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p s x₀ r L τ x : ℝ) : ℝ :=
  physicalKSNormalizedVelocity φ hφ p s x₀ r (L*τ) (L*x)

theorem finiteProtectedHLSlowVelocity_space_smooth (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) {p s x₀ r L τ : ℝ}
    (ht : 0<s+r^4*(L*τ)) :
    ContDiff ℝ 4 (finiteProtectedHLSlowVelocity φ hφ p s x₀ r L τ) := by
  exact (physicalKSNormalizedVelocity_space_smooth φ hφ ht).comp (by fun_prop)

theorem hasDerivAt_finiteProtectedHLSlowVelocity_PDE (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) {p s x₀ r L τ : ℝ}
    (hL : 0<L) (ht : 0<s+r^4*(L*τ)) (x : ℝ) :
    let U := finiteProtectedHLSlowVelocity φ hφ p s x₀ r L
    HasDerivAt (fun z => U z x)
      (-(L^3)⁻¹*iteratedDeriv 4 (U τ) x-(r^2/L)*iteratedDeriv 2 (U τ) x-
        U τ x*deriv (U τ) x) τ := by
  dsimp only
  let V := physicalKSNormalizedVelocity φ hφ p s x₀ r (L*τ)
  let U := finiteProtectedHLSlowVelocity φ hφ p s x₀ r L τ
  have hc : ContDiff ℝ 4 V := physicalKSNormalizedVelocity_space_smooth φ hφ ht
  have hd (j : ℕ) (hj : j≤4) : iteratedDeriv j U x=L^j*iteratedDeriv j V (L*x) := by
    change iteratedDeriv j (fun y => V (L*y)) x = _
    exact congrFun (iteratedDeriv_comp_const_mul
      (hc.of_le (show (j : ℕ∞ω)≤4 by exact_mod_cast hj)) L) x
  have hh := (hasDerivAt_physicalKSNormalizedVelocity_PDE φ hφ (p := p) (x₀ := x₀) ht (L*x)).comp τ
    ((hasDerivAt_id τ).const_mul L)
  change HasDerivAt (fun z => finiteProtectedHLSlowVelocity φ hφ p s x₀ r L z x)
    ((-iteratedDeriv 4 V (L*x)-r^2*iteratedDeriv 2 V (L*x)-V (L*x)*deriv V (L*x))*(L*1)) τ at hh
  apply hh.congr_deriv
  change _ = -(L^3)⁻¹*iteratedDeriv 4 U x-(r^2/L)*iteratedDeriv 2 U x-U x*deriv U x
  rw [←iteratedDeriv_one (f := U),hd 4 (by decide),hd 2 (by decide),hd 1 (by decide),iteratedDeriv_one]
  change _ = -(L^3)⁻¹*(L^4*iteratedDeriv 4 V (L*x))-
    (r^2/L)*(L^2*iteratedDeriv 2 V (L*x))-V (L*x)*(L^1*deriv V (L*x))
  field_simp [hL.ne']

/-- The complete entropy source on the same long actual window. Neither
the anti-diffusive square nor its large eta^2/nu ratio is discarded. -/
theorem physicalKS_finiteProtectedHL_slow_entropy_source (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) {p s x₀ r L τ : ℝ}
    (hL : 0<L) (ht : 0<s+r^4*(L*τ)) (x m : ℝ) :
    let U := finiteProtectedHLSlowVelocity φ hφ p s x₀ r L
    deriv (fun z => (U z x-m)^2/2) τ+
      deriv (fun y => finiteProtectedHLEntropyFlux (U τ y) m) x=
      -(L^3)⁻¹*(iteratedDeriv 2 (U τ) x)^2+(r^2/L)*(deriv (U τ) x)^2+
        deriv (finiteProtectedHLEntropyStress (U τ) ((L^3)⁻¹) (r^2/L) m) x := by
  exact finiteProtectedHL_entropy_source
    (finiteProtectedHLSlowVelocity_space_smooth φ hφ ht)
    (hasDerivAt_finiteProtectedHLSlowVelocity_PDE φ hφ hL ht x)

/-- Exact return of the anti-diffusive residual to the physical height.
For r=A^(-1/3) the right side is (A^(2/3)*ell)/2. -/
theorem finiteProtectedHL_physical_residual_floor {r L ell : ℝ}
    (hr : 0<r) (hL : 0<L) (hell : ell=2*r^4*L) :
    (L/r^2)*((1/L)*((r^2/L)^2/((L^3)⁻¹)))=ell/(2*r^2) := by
  rw [hell]
  field_simp [hr.ne',hL.ne']


end KS.Stability
