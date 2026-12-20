import KS.Stability.Estimates.ConservativeCopy
open Set MeasureTheory
open scoped NNReal
namespace KS.Stability

theorem slopeU_prefix (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ≥0) {a T : ℝ≥0} (ha : a ≤ T) (f : realL2Space) :
    prefixRestrict ha (slopeU φ hφ s T f) = slopeU φ hφ s a f := by
  let z := slopeU φ hφ s T f
  let u := shiftedKSHeightSlope φ hφ s T
  have hz : z = slopeMap T u f.val z := ((conservative_operator φ hφ s T).choose_spec f).2 z |>.mpr rfl
  apply slopeU_agrees
  exact (congrArg (prefixRestrict ha) hz).trans (slope_map_prefix ha u z f.val)

theorem slopeU_shift (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ≥0) {a b T : ℝ≥0} (hab : a+b ≤ T) (f : realL2Space) :
    let z := slopeU φ hφ s T f
    let r := shiftTime hab (initialTime b)
    let g : realL2Space := ⟨z r,((conservative_operator φ hφ s T).choose_spec f).1 r⟩
    shiftTrajectory hab z = slopeU φ hφ (s+a) b g := by
  intro z r g
  let u := shiftedKSHeightSlope φ hφ s T
  have hz : z = slopeMap T u f.val z := ((conservative_operator φ hφ s T).choose_spec f).2 z |>.mpr rfl
  have hu : shiftTrajectory hab u = shiftedKSHeightSlope φ hφ (s+a) b := by
    apply ContinuousMap.ext
    intro t
    change h1D1 (globalHeight φ hφ (s+(a+timeNNReal t))) = h1D1 (globalHeight φ hφ ((s+a)+timeNNReal t))
    rw [add_assoc]
  apply slopeU_agrees
  apply ContinuousMap.ext
  intro t
  have H := slope_map_shift hab u z f.val t
  rw [← hz,hu] at H
  exact H

end KS.Stability