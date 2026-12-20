import KS.Stability.Reverse.C1StoppedWindowBalance
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- After fixing the common C1 foot bound, the stopping threshold is
uniform over all deeper amplitudes, time slabs, solutions and layers. -/
theorem reverse_c1_deep_absorption {α κ : ℝ} (hα : 0<α) (hE : 0<4/3-α-2*κ) (E : ℝ) :
    ∃ b : ℝ,1<b ∧ ∀ V : ℝ,b≤V → 4-V^(4/3-α-2*κ)/256+E*V^(-2/3-α)≤0 := by
  have h₁ := (tendsto_rpow_atTop hE).eventually (eventually_ge_atTop (2048:ℝ))
  have h₂ := (tendsto_rpow_atTop (show 0<2-2*κ by linarith)).eventually (eventually_ge_atTop (512*E))
  obtain ⟨b,hb⟩ := eventually_atTop.1 (h₁.and h₂)
  refine ⟨max 2 b,(by linarith [le_max_left (2:ℝ) b]),?_⟩
  intro V hV
  obtain ⟨p,q⟩ := hb V ((le_max_right ..).trans hV)
  have v₀ : 0<V := by linarith [le_max_left (2:ℝ) b]
  have prod := mul_le_mul_of_nonneg_right q (Real.rpow_nonneg v₀.le (-2/3-α))
  change 512*E*V^(-2/3-α)≤V^(2-2*κ)*V^(-2/3-α) at prod
  rw [←Real.rpow_add v₀,show (2-2*κ)+(-2/3-α)=4/3-α-2*κ by ring] at prod
  change 2048≤V^(4/3-α-2*κ) at p
  linarith only [prod,p]
end KS.Stability
