import KS.Stability.SeparatedScales.PolylogRootBackground
import KS.Stability.SeparatedScales.PolylogRootFirstMass
import KS.Stability.JointWalls.StrictLargeRoot
open Set MeasureTheory
open scoped NNReal
namespace KS.Stability
/-- Actual root window background with all constants fixed before the
solution and horizon. -/
theorem polylog_actual_root_background (R : ℝ≥0) :
    ∃ A : ℝ,0≤A ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ),‖h1D1 φ‖≤(R:ℝ) →
      ∀ δ H : ℝ≥0,0<δ → δ≤1 → ∃ M : ℝ,1≤M ∧ M≤A*(1+Real.log (2+((δ:ℝ)+H.val)))^(32:ℝ) ∧
        ∀ s∈Icc (2+(δ:ℝ)) (2+(δ:ℝ)+H.val),∀ x,|physicalKSHeightSlope φ hφ s x|≤M :=
  polylog_root_background R actual_polylog_root_first_mass_for_reentry

/-- Uniform polylog protection is produced from the initial slope L²
radius. The sole remaining analytic premise is the complete, genuinely
protected canonical window operator estimate. -/
theorem polylog_strict_pair_from_root_rate (R : ℝ≥0) (m d α κ ct r : ℝ) (m1 : 1≤m)
    (hd : 0≤d) (hα : 0≤α) (hκ : 0≤κ) (hct : 0<ct) (hr : 0≤r)
    (full : JointWallLargeRootRate R m d α κ ct r) :
    ∃ C β : ℝ,0<C ∧ 0≤β ∧ ∀ (T : ℝ≥0) (V W : RealH3),
      ‖h1D1 (h3ToH1 V.val)‖≤(R:ℝ) → ‖h1D1 (h3ToH1 W.val)‖≤(R:ℝ) →
      ∀ t : TimeInterval T,h2N2 (h3D1ToH2 (finiteH3HeightSolutionMap T V t)-h3D1ToH2 (finiteH3HeightSolutionMap T W t))≤
        C*Real.exp (β*t.val)*h2N2 (h3D1ToH2 (V.val-W.val)) := by
  obtain ⟨A,hA,bg⟩ := polylog_actual_root_background R
  exact joint_wall_strict_pair_from_large_root R m A 32 d α κ ct r m1 (by norm_num) hA hd hα hκ hct hr bg full

end KS.Stability