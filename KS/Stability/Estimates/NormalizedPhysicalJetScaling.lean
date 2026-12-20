import KS.Stability.PhysicalSpace.ActualNormalizedCutoffFourier

open Set
open scoped ContDiff

namespace KS.Stability

/-- At each true positive time, the nonzero spatial jets return to
physical size by exactly the corresponding power of r. -/
theorem physicalKS_normalized_positive_jet_scaling (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) {p s x₀ r τ : ℝ} (ht : 0 < s+r^4*τ)
    (n : ℕ) (hn₀ : 0 < n) (hn : n ≤ 4) (x : ℝ) :
    iteratedDeriv n (physicalKSNormalizedVelocity φ hφ p s x₀ r τ) x =
      r^(n+3)*iteratedDeriv n (physicalKSHeightSlope φ hφ (s+r^4*τ))
        (x₀+r*x+p*((s+r^4*τ)-s)) := by
  let t := s+r^4*τ
  let U := physicalKSHeightSlope φ hφ t
  let v := fun y : ℝ => -p+U (y+(x₀+p*(t-s)))
  have hC : ContDiff ℝ n v :=
    contDiff_const.add (((physicalKSHeightSlope_space_contDiff_four φ hφ ht).of_le
      (by exact_mod_cast hn)).comp (by show ContDiff ℝ n (fun y : ℝ => y+(x₀+p*(t-s))); fun_prop))
  have E : physicalKSNormalizedVelocity φ hφ p s x₀ r τ = fun y => r^3*v (r*y) := by
    funext y
    unfold physicalKSNormalizedVelocity physicalKSGalileanVelocity
    change r^3*(U (x₀+r*y+p*(t-s))-p) = r^3*v (r*y)
    dsimp only [v]
    rw [show r*y+(x₀+p*(t-s)) = x₀+r*y+p*(t-s) by ring,sub_eq_neg_add]
  rw [E,iteratedDeriv_const_mul_field (r^3) (fun y => v (r*y)),
    congrFun (iteratedDeriv_comp_const_mul hC r) x]
  have E₂ : iteratedDeriv n v (r*x) =
      iteratedDeriv n U (r*x+(x₀+p*(t-s))) := by
    dsimp only [v]
    rw [iteratedDeriv_const_add hn₀,iteratedDeriv_comp_add_const]
  change r^3*(r^n*iteratedDeriv n v (r*x)) = _
  rw [E₂,show r*x+(x₀+p*(t-s))=x₀+r*x+p*(t-s) by ring,pow_add]
  ring


end KS.Stability
