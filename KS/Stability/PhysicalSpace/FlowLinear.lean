import KS.Stability.PhysicalSpace.LinearizedHeightFiniteUnique

open MeasureTheory
open scoped NNReal
namespace KS.Stability
variable {φ : H1} {hφ : star (h1ToL2 φ) = h1ToL2 φ} {s T : ℝ≥0}
variable {a b : H1} {P Q : C(TimeInterval T,H1)}

theorem flow_add (hP : IsPhysicalLinearizedHeight φ hφ s T a P)
    (hQ : IsPhysicalLinearizedHeight φ hφ s T b Q) :
    IsPhysicalLinearizedHeight φ hφ s T (a+b) (P+Q) := by
  refine ⟨by simp [hP.1,hQ.1],?_,?_⟩
  · intro t
    simp only [ContinuousMap.add_apply,map_add,← conjugationL2_apply,map_add]
    simp only [conjugationL2_apply,hP.2.1,hQ.2.1]
  · intro ψ t
    have H (r : ℝ) : linearizedHeightWeakRHS φ hφ s T (P+Q) ψ r =
        linearizedHeightWeakRHS φ hφ s T P ψ r + linearizedHeightWeakRHS φ hφ s T Q ψ r := by
      simp only [linearizedHeightWeakRHS,ContinuousMap.add_apply,map_add,add_apply]
      abel
    simp only [H,ContinuousMap.add_apply,map_add]
    rw [intervalIntegral.integral_add
      ((continuous_linearizedHeightWeakRHS _ _ _ _ P ψ).intervalIntegrable _ _)
      ((continuous_linearizedHeightWeakRHS _ _ _ _ Q ψ).intervalIntegrable _ _),
      ← hP.2.2 ψ t, ← hQ.2.2 ψ t]
    abel

theorem flow_smul (hP : IsPhysicalLinearizedHeight φ hφ s T a P) (r : ℝ) :
    IsPhysicalLinearizedHeight φ hφ s T (r • a) (r • P) := by
  refine ⟨by simp [hP.1],?_,?_⟩
  · intro t
    simp only [ContinuousMap.smul_apply,ContinuousLinearMap.map_smul_of_tower,star_real_smul_L2,hP.2.1]
  · intro ψ t
    have H (v : ℝ) : linearizedHeightWeakRHS φ hφ s T (r • P) ψ v =
        r • linearizedHeightWeakRHS φ hφ s T P ψ v := by
      simp only [linearizedHeightWeakRHS,ContinuousMap.smul_apply,ContinuousLinearMap.map_smul_of_tower,
        smul_apply,smul_add,smul_sub,map_add]
    simp only [H,ContinuousMap.smul_apply,ContinuousLinearMap.map_smul_of_tower,
      intervalIntegral.integral_smul,← smul_sub,hP.2.2]

end KS.Stability
