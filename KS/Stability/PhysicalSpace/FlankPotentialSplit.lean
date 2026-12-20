import KS.Stability.PhysicalSpace.FlankMaterialIdentity
import KS.Stability.PhysicalSpace.FlankFourthSpatialDerivative

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

/-- In source 7441 W2 the material part of the zero-order coefficient
has the same two KS jets as in the actual background equation. Only
the explicitly bounded parameter term is subtracted here. -/
theorem physicalTwoFlankWeight_potential_split (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (r : ℝ) (hr : 0 < r)
    {K : ℝ} (hK : 0 < K) (r₀ r₁ : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    let U := physicalKSHeightSlope φ hφ
    let m := physicalTwoFlankCenter φ hφ r hr
    let a := physicalTwoFlankAmplitude φ hφ r hr K
    let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁
    let v := (U t x-m t x)/a t x
    let fp := deriv (flankReferenceProfile r₀ r₁) v
    let mat := fun g : ℝ → ℝ → ℝ => deriv (fun τ => g τ x) t+U t x*deriv (g t) x
    iteratedDeriv 4 (w t) x+iteratedDeriv 2 (w t) x-
      deriv (w t*U t) x-deriv (fun τ => w τ x) t =
      iteratedDeriv 4 (w t) x+iteratedDeriv 2 (w t) x-w t x*deriv (U t) x+
        fp*(iteratedDeriv 4 (U t) x+iteratedDeriv 2 (U t) x)/a t x+
        fp*(mat m+v*mat a)/a t x := by
  dsimp only
  let U := physicalKSHeightSlope φ hφ
  let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁
  have hw := ((physicalTwoFlankWeight_space_contDiff_four φ hφ r hr hK r₀ r₁ ht).differentiable
    (by norm_num) x).hasDerivAt
  have hu := ((physicalKSHeightSlope_space_contDiff_four φ hφ ht).differentiable
    (by norm_num) x).hasDerivAt
  have hp := (hw.mul hu).deriv
  rw [hp]
  have h := physicalTwoFlankWeight_material_identity φ hφ r hr hK r₀ r₁ ht x
  dsimp only at h
  linear_combination -h


end KS.Stability
