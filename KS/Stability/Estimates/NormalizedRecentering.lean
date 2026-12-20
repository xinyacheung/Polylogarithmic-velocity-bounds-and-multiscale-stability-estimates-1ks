import KS.Stability.PhysicalSpace.ActualNormalizedCutoffFourier

open Set
open scoped ContDiff

namespace KS.Stability

/-- Translation of the spatial and temporal center within one fixed
Galilean frame. The new physical origin must move with that frame. -/
theorem physicalKSNormalizedVelocity_recentering (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (p s x₀ r u v t y : ℝ) :
    physicalKSNormalizedVelocity φ hφ p (s+r^4*u) (x₀+r*v+p*(r^4*u)) r t y =
      physicalKSNormalizedVelocity φ hφ p s x₀ r (u+t) (v+y) := by
  unfold physicalKSNormalizedVelocity physicalKSGalileanVelocity
  have ht : s+r^4*u+r^4*t = s+r^4*(u+t) := by ring
  rw [ht]
  have hx : x₀+r*v+p*(r^4*u)+r*y+
      p*(s+r^4*(u+t)-(s+r^4*u)) = x₀+r*(v+y)+p*(s+r^4*(u+t)-s) := by ring
  rw [hx]

theorem physicalKSNormalizedVelocity_recentering_jet (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (p s x₀ r u v t y : ℝ) (j : ℕ) :
    iteratedDeriv j (physicalKSNormalizedVelocity φ hφ p (s+r^4*u) (x₀+r*v+p*(r^4*u)) r t) y =
      iteratedDeriv j (physicalKSNormalizedVelocity φ hφ p s x₀ r (u+t)) (v+y) := by
  have e : physicalKSNormalizedVelocity φ hφ p (s+r^4*u) (x₀+r*v+p*(r^4*u)) r t =
      fun z => physicalKSNormalizedVelocity φ hφ p s x₀ r (u+t) (z+v) := by
    funext z
    rw [add_comm z v]
    exact physicalKSNormalizedVelocity_recentering φ hφ p s x₀ r u v t z
  rw [e,iteratedDeriv_comp_add_const]
  exact congrArg _ (add_comm y v)


end KS.Stability
