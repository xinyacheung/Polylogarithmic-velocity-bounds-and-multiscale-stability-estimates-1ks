import KS.Stability.Localization.StrongSubsequence
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
open Set MeasureTheory Filter
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace KS.Stability
local instance : Fact (1≤(4:ℝ≥0∞)) := ⟨by norm_num⟩
/-- Fixed-band compactness on a compact box is in the actual strong L⁴
metric. Each tolerance may use a different derivative constant, and a
different index beyond which the translation estimate applies. -/
theorem local_strong_fourth_ascoli {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (μ : Measure Z) [IsFiniteMeasure μ]
    (u : ℕ → Lp ℝ 4 μ)
    (smooth : ∀ ε : ℝ,0<ε → ∃ (v : ℕ → Z →ᵇ ℝ) (K : ℝ≥0) (M : ℝ),
      (∀ n,LipschitzWith K (v n)) ∧ (∀ n z, |v n z|≤M) ∧
      ∀ᶠ n in atTop,dist (u n) (BoundedContinuousFunction.toLp 4 μ ℝ (v n))<ε) :
    ∃ w : Lp ℝ 4 μ,∃ sub : ℕ → ℕ,StrictMono sub ∧ Tendsto (u ∘ sub) atTop (𝓝 w) := by
  apply local_strong_subsequence_of_approximations
  intro ε hp
  obtain ⟨v,K,M,lip,cap,near⟩ := smooth ε hp
  let T := BoundedContinuousFunction.toLp (E:=ℝ) 4 μ ℝ
  refine ⟨fun n => T (v n),?_,near⟩
  let A := range v
  have equi : Equicontinuous (fun f : A => ((f.val : Z →ᵇ ℝ) : Z → ℝ)) := by
    apply UniformEquicontinuous.equicontinuous
    apply LipschitzWith.uniformEquicontinuous _ K
    rintro ⟨_,n,rfl⟩; exact lip n
  have compact := BoundedContinuousFunction.arzela_ascoli (Icc (-M) M) isCompact_Icc A
    (by rintro _ z ⟨n,rfl⟩; exact abs_le.mp (cap n z)) equi
  apply (compact.image T.continuous).totallyBounded.subset
  rintro _ ⟨n,rfl⟩
  exact ⟨v n,subset_closure (mem_range_self n),rfl⟩
end KS.Stability


