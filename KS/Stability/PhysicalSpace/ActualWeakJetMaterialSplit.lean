import KS.Stability.PhysicalSpace.ActualFiniteSignedPressure
import KS.Stability.PhysicalSpace.LinearizedHeightWeakJet

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators

namespace KS.Stability

/-- Undo the expanded weak-jet form using only the actual weak
curvature slot. The integrated transport, foot residuals and material
dissipation multiply the square of the zeroth jet. -/
theorem weak_jet_density_eq_conjugated_squares (B A H m W W₁ W₂ : ℝ) :
    let E := Real.exp (-B)
    let Y := E*W
    let Y₁ := E*(W₁-A*W)
    let Y₂ := E*(W₂-2*A*W₁+(A^2-H)*W)
    linearizedHeightWeakJetDensity B A H m W W₁ W₂ =
      -((Y₂+A^2*Y)^2)+(2*A*Y₁+H*Y)^2+Y₁^2-(A*Y)^2+m*Y^2 := by
  dsimp only
  unfold linearizedHeightWeakJetDensity
  rw [show -2*B = -B+(-B) by ring,Real.exp_add]
  ring

/-- Keep the physical slope pressure and common linear term once,
and each actual interpolated foot, geometry and slope square once. -/
theorem physicalFiniteSignedWeakPressure_split
    {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (p s₀ : ℝ) (z : ℝ × ℝ) (Y : ℝ) :
    let x := z.2+p*(z.1-s₀)
    let q := deriv (physicalKSHeightSlope φ hφ z.1) x
    let e := physicalKSHeightLinearTerm φ hφ z.1 x
    let Θ := ∑ i,(j i).θ
    let e_c := ∑ i,(j i).θ*(j i).observedFootError p s₀ z
    let G := ∑ i,(j i).θ/2*((j i).observedGeometry p s₀ z.1 z.2)
    let D := ∑ i,(j i).θ*(deriv ((j i).bareObservation p s₀ z.1) z.2)^2
    physicalFiniteSignedWeakPressure j p s₀ z*Y^2 =
      (q/2-Θ*e/2+e_c/2-G-D/4)*Y^2 := by
  dsimp only
  let e := physicalKSHeightLinearTerm φ hφ z.1 (z.2+p*(z.1-s₀))
  let θ := fun i : Fin n => (j i).θ
  let ec := fun i : Fin n => (j i).observedFootError p s₀ z
  let G := fun i : Fin n => (j i).observedGeometry p s₀ z.1 z.2
  let D := fun i : Fin n => (deriv ((j i).bareObservation p s₀ z.1) z.2)^2
  have hSum :
      (∑ i,θ i/2*(e-ec i+G i+D i/2)) =
        (∑ i,θ i)*e/2-(∑ i,θ i*ec i)/2+(∑ i,θ i/2*G i)+(∑ i,θ i*D i)/4 := by
    calc
      _ = ∑ i,(θ i*e/2-θ i*ec i/2+θ i/2*G i+θ i*D i/4) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,div_eq_mul_inv,←Finset.sum_mul]
  change ((deriv (physicalKSHeightSlope φ hφ z.1) (z.2+p*(z.1-s₀))/2)-
    (∑ i,θ i/2*(e-ec i+G i+D i/2)))*Y^2 = _
  rw [hSum]
  dsimp only [θ,e,ec,G,D]
  ring


end KS.Stability
