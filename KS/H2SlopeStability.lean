import KS.Stability.SeparatedScales.ReceiverStrictPair
import KS.Stability.SeparatedScales.ForwardPhaseLivePrice
import KS.Stability.SeparatedScales.ForwardPhaseShapeSchedule

/-! # Global H² stability of the slope on the real line -/

open Set MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators

namespace KS
open Stability

/-- A single pair of constants works for every time horizon and every pair of
initial slopes in the same L² ball. The H² norm is the physical norm of the
difference of the slopes of the H³ height solutions. -/
theorem global_h2_slope_stability_on_ball (R : ℝ≥0) :
    ∃ C β : ℝ, 0 < C ∧ 0 ≤ β ∧ ∀ (T : ℝ≥0) (V W : RealH3),
      ‖h2ToL2 (h3D1ToH2 V.val)‖ ≤ (R : ℝ) → ‖h2ToL2 (h3D1ToH2 W.val)‖ ≤ (R : ℝ) →
      ∀ t : TimeInterval T,
        h2N2 (h3D1ToH2 (finiteH3HeightSolutionMap T V t) -
          h3D1ToH2 (finiteH3HeightSolutionMap T W t)) ≤
          C * Real.exp (β * t.val) * h2N2 (h3D1ToH2 (V.val - W.val)) := by
  obtain ⟨_, _, _, _, _, _, F, _, box, _⟩ := ForwardPhase.joint_frozen_shape_schedule
  obtain ⟨B₀, B, J, Bg, _, _, jp, bgp, terminal⟩ := separated_scale_receiver_strict_pair F
  obtain ⟨Bcost, cp, low⟩ :=
    ForwardPhase.low_order_at_root F (zero_le_one.trans jp) (by norm_num : (0 : ℝ) < 19 / 200)
  obtain ⟨f, g, fp, gp, funded⟩ :=
    ForwardPhase.physical_live_price (B₀ := B₀) (B := B) F cp (zero_le_one.trans bgp) box low
  simpa only [h1D1_h3ToH1] using terminal fp gp (by norm_num : (0 : ℝ) < 19 / 200) funded R

/-- The constants depend only on the sum of the two initial L² slope norms,
independently of the time horizon. -/
theorem global_h2_slope_stability :
    ∃ C β : ℝ≥0 → ℝ, (∀ R, 0 < C R ∧ 0 ≤ β R) ∧ ∀ (V W : RealH3),
    let R := ‖h2ToL2 (h3D1ToH2 V.val)‖₊ + ‖h2ToL2 (h3D1ToH2 W.val)‖₊
    ∀ (T : ℝ≥0) (t : TimeInterval T),
      h2N2 (h3D1ToH2 (finiteH3HeightSolutionMap T V t) -
        h3D1ToH2 (finiteH3HeightSolutionMap T W t)) ≤
        C R * Real.exp (β R * t.val) * h2N2 (h3D1ToH2 (V.val - W.val)) := by
  choose C β cp bp all using global_h2_slope_stability_on_ball
  refine ⟨C, β, fun R => ⟨cp R, bp R⟩, ?_⟩
  intro V W R T t
  apply all R T V W _ _ t
  · change ‖h2ToL2 (h3D1ToH2 V.val)‖ ≤ ‖h2ToL2 (h3D1ToH2 V.val)‖ + ‖h2ToL2 (h3D1ToH2 W.val)‖
    exact le_add_of_nonneg_right (norm_nonneg _)
  · change ‖h2ToL2 (h3D1ToH2 W.val)‖ ≤ ‖h2ToL2 (h3D1ToH2 V.val)‖ + ‖h2ToL2 (h3D1ToH2 W.val)‖
    exact le_add_of_nonneg_left (norm_nonneg _)

end KS
