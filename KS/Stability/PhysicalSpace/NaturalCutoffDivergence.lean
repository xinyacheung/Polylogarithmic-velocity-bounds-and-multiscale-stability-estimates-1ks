import KS.Stability.PhysicalSpace.FlankFourthSpatialDerivative
import KS.Stability.PhysicalSpace.SlopePDE
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open scoped ContDiff

namespace KS.Stability

/-- The conservative cutoff error uses derivatives of products with
cutoff derivatives. Each input (χ^{(i)}U) is supported on the shell,
so the local amplitude estimate need not assume any jet bound there. -/
theorem quartic_cutoff_divergence_identity (χ v : ℝ → ℝ)
    (hχ : ContDiff ℝ 4 χ) (hv : ContDiff ℝ 4 v) (x : ℝ) :
    iteratedDeriv 4 (χ*v) x + iteratedDeriv 2 (χ*v) x -
        χ x*(iteratedDeriv 4 v x + iteratedDeriv 2 v x) =
      4*iteratedDeriv 3 (deriv χ*v) x -
        6*iteratedDeriv 2 (iteratedDeriv 2 χ*v) x +
        4*deriv (iteratedDeriv 3 χ*v) x-(iteratedDeriv 4 χ x)*v x +
        2*deriv (deriv χ*v) x-(iteratedDeriv 2 χ x)*v x := by
  have hc₁ : ContDiff ℝ 3 (deriv χ) := by
    exact hχ.deriv'
  have hc₂ : ContDiff ℝ 2 (iteratedDeriv 2 χ) := by
    simpa only [show (2 : ℕ) = 1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one] using hc₁.deriv'
  have hc₃ : ContDiff ℝ 1 (iteratedDeriv 3 χ) := by
    rw [show (3 : ℕ) = 2+1 by decide,iteratedDeriv_succ]
    exact hc₂.deriv'
  have le3 : ((3 : ℕ) : ℕ∞ω) ≤ 4 := by norm_num
  have le2 : ((2 : ℕ) : ℕ∞ω) ≤ 4 := by norm_num
  have le1 : ((1 : ℕ) : ℕ∞ω) ≤ 4 := by norm_num
  have le13 : ((1 : ℕ) : ℕ∞ω) ≤ 3 := by norm_num
  rw [←iteratedDeriv_one (f := iteratedDeriv 3 χ*v), ←iteratedDeriv_one (f := deriv χ*v)]
  rw [iteratedDeriv_mul hχ.contDiffAt hv.contDiffAt,
    iteratedDeriv_mul (hχ.of_le le2).contDiffAt (hv.of_le le2).contDiffAt,
    iteratedDeriv_mul hc₁.contDiffAt (hv.of_le le3).contDiffAt,
    iteratedDeriv_mul hc₂.contDiffAt (hv.of_le le2).contDiffAt,
    iteratedDeriv_mul hc₃.contDiffAt (hv.of_le le1).contDiffAt,
    iteratedDeriv_mul (hc₁.of_le le13).contDiffAt (hv.of_le le1).contDiffAt]

  norm_num [Nat.choose,Finset.sum_range_succ,iteratedDeriv_zero,iteratedDeriv_eq_iterate,Function.iterate_add_apply,Function.iterate_succ_apply]
  ring

/-- The physical KS slope with a spatial cutoff satisfies the exact
conservative localized equation, without neglecting the nonlinear shell. -/
theorem physicalKS_slope_cutoff_divergence (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) {t : ℝ} (ht : 0 < t)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 4 χ) (x : ℝ) :
    let v := physicalKSHeightSlope φ hφ t
    let V := χ*v
    HasDerivAt (fun s => χ x*physicalKSHeightSlope φ hφ s x)
      (-(iteratedDeriv 4 V x)-iteratedDeriv 2 V x-
        deriv (fun y => χ y*(v y)^2/2) x+
        4*iteratedDeriv 3 (deriv χ*v) x-
        6*iteratedDeriv 2 (iteratedDeriv 2 χ*v) x+
        4*deriv (iteratedDeriv 3 χ*v) x-(iteratedDeriv 4 χ x)*v x+
        2*deriv (deriv χ*v) x-(iteratedDeriv 2 χ x)*v x+
        deriv χ x*(v x)^2/2) t := by
  dsimp only
  let v := physicalKSHeightSlope φ hφ t
  have hv : ContDiff ℝ 4 v := physicalKSHeightSlope_space_contDiff_four φ hφ ht
  have hv₁ := (hv.differentiable (by norm_num) x).hasDerivAt
  have hχ₁ := (hχ.differentiable (by norm_num) x).hasDerivAt
  have hF : deriv (fun y => χ y*(v y)^2/2) x =
      deriv χ x*(v x)^2/2+χ x*v x*deriv v x := by
    have d := ((hχ₁.mul (hv₁.pow 2)).div_const (2 : ℝ)).deriv
    change deriv (fun y => χ y*(v y)^2/2) x = _ at d
    rw [d]
    simp only [Pi.pow_apply,Nat.reduceSub,pow_one,Nat.cast_ofNat]
    ring
  have hP := (hasDerivAt_physicalKSHeightSlope_PDE φ hφ ht x).const_mul (χ x)
  apply hP.congr_deriv
  rw [hF]
  have he := quartic_cutoff_divergence_identity χ v hχ hv x
  dsimp only [v] at he ⊢
  nlinarith only [he]


end KS.Stability
