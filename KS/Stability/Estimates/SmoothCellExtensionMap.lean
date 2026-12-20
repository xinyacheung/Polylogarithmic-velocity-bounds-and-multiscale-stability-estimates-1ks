import KS.Stability.Estimates.SmoothApproximationSlots
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv
open Set Filter MeasureTheory Metric
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Compress the outside of a reference cell into a given physical collar.
Matching the identity on a neighborhood preserves both spatial jets at
both walls. -/
theorem smooth_cell_extension_map (d : ℝ) (hd : 0<d) :
    ∃ (F : ℝ → ℝ) (K J : ℝ≥0),ContDiff ℝ ∞ F ∧ LipschitzWith K F ∧ LipschitzWith J (deriv F) ∧
      (∀ y,F y∈Icc (-d) (1+d)) ∧ ∀ y∈Icc (0:ℝ) 1,F=ᶠ[𝓝 y] id := by
  let c : ℝ := 1/2
  let χ : ContDiffBump c := ⟨1/2+d/2,1/2+d,by linarith,by linarith⟩
  let G := fun y : ℝ => χ y*(y-c)
  have hc : HasCompactSupport G := χ.hasCompactSupport.mul_right
  have hs : ContDiff ℝ ∞ G := χ.contDiff.mul (contDiff_id.sub contDiff_const)
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hs (by simp)
  have hs' : ContDiff ℝ ∞ (deriv G) := hs.deriv'
  obtain ⟨J,hJ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc.deriv hs' (by simp)
  let F := fun y : ℝ => c+G y
  have hD : deriv F=deriv G := by
    funext y
    exact (((hs.differentiable (by simp) y).hasDerivAt).const_add c).deriv
  refine ⟨F,K,J,contDiff_const.add hs,?_,hD ▸ hJ,?_,?_⟩
  · apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    simpa only [F,dist_add_left] using hK.dist_le_mul x y
  · intro y
    by_cases h : χ.rOut≤dist y c
    · change c+χ y*(y-c)∈Icc (-d) (1+d)
      rw [χ.zero_of_le_dist h,zero_mul,add_zero]
      dsimp only [c]
      constructor <;> linarith
    · have h' : |y-c|<1/2+d := by simpa only [χ,Real.dist_eq] using lt_of_not_ge h
      have hχ : 0≤χ y := χ.nonneg
      have hχ' : χ y≤1 := χ.le_one
      change c+χ y*(y-c)∈Icc (-d) (1+d)
      have hh := abs_lt.mp h'
      dsimp only [c] at *
      constructor <;> nlinarith only [mul_nonneg hχ (sub_nonneg.mpr hh.1.le),mul_nonneg hχ (sub_nonneg.mpr hh.2.le),
        mul_nonneg (sub_nonneg.mpr hχ') (show 0≤1/2+d by linarith)]
  · intro y hy
    have H : y∈ball c χ.rIn := by
      change dist y c<1/2+d/2
      rw [Real.dist_eq,abs_lt]
      dsimp only [c]
      constructor <;> linarith only [hy.1,hy.2,hd]
    filter_upwards [χ.eventuallyEq_one_of_mem_ball H] with z hz
    change χ z=1 at hz
    change c+χ z*(z-c)=z
    rw [hz,one_mul]; ring
end KS.Stability