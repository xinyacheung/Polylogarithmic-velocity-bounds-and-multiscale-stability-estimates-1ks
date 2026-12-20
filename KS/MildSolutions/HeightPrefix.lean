module

public import KS.MildSolutions.GlobalMildSolution
public import KS.MildSolutions.MildHeight
public import KS.MildSolutions.Prefix

/-! # Prefix compatibility of the actual height formula and its H¹ lift -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal

namespace KS

theorem prefixRestrict_heightDuhamelTrajectory {b T : ℝ≥0} (hb : b ≤ T) (u : Trajectory T) :
    prefixRestrict hb (heightDuhamelTrajectory T u) =
      heightDuhamelTrajectory b (prefixRestrict hb u) := by
  apply ContinuousMap.ext
  intro t
  simp only [prefixRestrict_apply, heightDuhamelTrajectory_apply, heightDuhamelValue_eq_originalIntegral]
  apply intervalIntegral.integral_congr_Ioo_of_le t.property.1
  intro s hs
  rw [heightDuhamelOriginalIntegrand_of_mem T u (prefixTime hb t) s
    ⟨hs.1.le, (hs.2.le.trans t.property.2).trans hb⟩ hs.2,
    heightDuhamelOriginalIntegrand_of_mem b (prefixRestrict hb u) t s
      ⟨hs.1.le, hs.2.le.trans t.property.2⟩ hs.2]
  rfl

theorem prefixRestrict_heightL2Trajectory {b T : ℝ≥0} (hb : b ≤ T) (φ₀ : H1)
    (u : Trajectory T) :
    prefixRestrict hb (heightL2Trajectory T φ₀ u) =
      heightL2Trajectory b φ₀ (prefixRestrict hb u) := by
  simp only [heightL2Trajectory, prefixRestrict_sub, prefixRestrict_linearTrajectory,
    prefixRestrict_heightDuhamelTrajectory]

theorem prefixRestrict_globalRestriction {b T : ℝ≥0} (hb : b ≤ T) (G : C(ℝ≥0, L2)) :
    prefixRestrict hb (globalRestriction T G) = globalRestriction b G :=
  ContinuousMap.ext fun _ => rfl

/-- The original finite height lift applied to the restriction of one fixed slope. -/
def finiteHeightFromGlobalSlope (φ₀ : H1) (G : C(ℝ≥0, L2))
    (hG : ∀ T : ℝ≥0, IsWeightedMildSolution 0 T (h1D1 φ₀) (globalRestriction T G))
    (T : ℝ≥0) : C(TimeInterval T, H1) :=
  mildHeightH1Trajectory T φ₀ (h1D1 φ₀) (globalRestriction T G) (hG T) rfl

theorem finiteHeightFromGlobalSlope_prefix {b T : ℝ≥0} (hb : b ≤ T) (φ₀ : H1) (G : C(ℝ≥0, L2))
    (hG : ∀ T : ℝ≥0, IsWeightedMildSolution 0 T (h1D1 φ₀) (globalRestriction T G)) :
    (finiteHeightFromGlobalSlope φ₀ G hG T).comp (prefixTime hb) =
      finiteHeightFromGlobalSlope φ₀ G hG b := by
  apply ContinuousMap.ext
  intro t
  apply h1ToL2_injective
  simp only [ContinuousMap.comp_apply, finiteHeightFromGlobalSlope, h1ToL2_mildHeightH1Trajectory]
  change prefixRestrict hb (heightL2Trajectory T φ₀ (globalRestriction T G)) t =
    heightL2Trajectory b φ₀ (globalRestriction b G) t
  rw [prefixRestrict_heightL2Trajectory, prefixRestrict_globalRestriction]

end KS
