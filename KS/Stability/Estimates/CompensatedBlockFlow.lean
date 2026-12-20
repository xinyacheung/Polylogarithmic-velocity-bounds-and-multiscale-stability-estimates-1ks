import KS.Stability.Estimates.RoughCompensationHeight
import KS.Stability.PhysicalSpace.LinearizedHeightFiniteSlope

open Set Filter MeasureTheory
open scoped NNReal
namespace KS.Stability

/-- Launch a true compensated primitive and its conservative derivative
from a rough L² block. Only the single shift length enters the initial
primitive norm. -/
theorem compensated_block_flow (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (a W : ℝ) (hW : 0 < W) (f : realL2Space)
    (hf : ∀ᵐ x ∂volume, x ∉ Ico a (a+W) → f.val x = 0) :
    ∃ (U : H1) (P : C(TimeInterval T,H1)),
      IsPhysicalLinearizedHeight φ hφ s T U P ∧
      (∀ᵐ x ∂volume, x ∉ Icc a (a+9*W) → h1ToL2 U x = 0) ∧
      ((h1D1 U : ℝ → ℂ) =ᵐ[volume] fun x => f.val x-f.val (x-8*W)) ∧
      ‖h1ToL2 U‖ ≤ 8*W*‖f‖ ∧
      heightSlopeTrajectory T P = linearTrajectory 0 T (h1D1 U) -
        linearizedSlopeDuhamel T (shiftedKSHeightSlope φ hφ s T) (heightSlopeTrajectory T P) ∧
      ∀ δ : ℝ≥0, 0 < δ → ∃ Z : C(Icc (δ : ℝ) (T : ℝ),H2), ∀ t,
        h2ToL2 (Z t) = h1D1 (P (includeTimeIntervalFrom δ T t)) := by
  let d := 8*W
  have hd : 0 ≤ d := by dsimp [d]; positivity
  obtain ⟨U,⟨hU,hD,hr,hn⟩,_⟩ := rough_compensation_height d hd f
  obtain ⟨P,hP,hz,htail⟩ := exists_physical_linearizedHeight_finite_with_conservative_slope φ hφ s T U hr
  refine ⟨U,P,hP,?_,hD,hn,hz,htail⟩
  let z := fun x => (f.val x).re
  let z' := (Icc a (a+W)).indicator z
  have he : z =ᵐ[volume] z' := by
    filter_upwards [hf] with x hx
    by_cases h : x ∈ Icc a (a+W)
    · simp [z',h]
    · have hnot : x ∉ Ico a (a+W) := fun hi => h ⟨hi.1,hi.2.le⟩
      simp [z',h,z,hx hnot]
  have hc := rough_compensation_congr d he
  have hsup := translatedCompensatedPrimitive_eq_zero_outside hd z'
    (fun x hx => indicator_of_notMem hx _)
  filter_upwards [hU] with x hx houtside
  have hnot : x ∉ Icc a ((a+W)+d) := by
    convert houtside using 2; dsimp only [d]; ring
  change h1ToL2 U x = 0
  rw [hx,show translatedCompensatedPrimitive d (fun u => (f.val u).re) x = 0 from
    (congrFun hc x).trans (hsup x hnot)]
  norm_num

end KS.Stability
