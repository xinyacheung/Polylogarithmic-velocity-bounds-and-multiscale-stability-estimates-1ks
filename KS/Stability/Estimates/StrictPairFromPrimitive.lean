import KS.Stability.Estimates.PairMeanValue
import KS.Stability.Estimates.UniformLongTangent
import KS.Stability.Estimates.EarlyPairBound
open Set
open scoped NNReal
namespace KS.Stability

/-- The strict all-time target reduces to the integrated primitive rate
on actual physical backgrounds, with every pair and window quantified
after the constants. -/
theorem strict_pair_from_primitive (R : ℝ≥0)
    (H : ∃ b γ : ℝ, 0 ≤ b ∧ 0 ≤ γ ∧ PrimitiveRate R b γ) :
    ∃ C β : ℝ, 0 < C ∧ 0 ≤ β ∧ ∀ (T : ℝ≥0) (V W : RealH3),
      ‖h1D1 (h3ToH1 V.val)‖ ≤ (R:ℝ) → ‖h1D1 (h3ToH1 W.val)‖ ≤ (R:ℝ) →
      ∀ t : TimeInterval T,
      h2N2 (h3D1ToH2 (finiteH3HeightSolutionMap T V t)-h3D1ToH2 (finiteH3HeightSolutionMap T W t)) ≤
        C*Real.exp (β*t.val)*h2N2 (h3D1ToH2 (V.val-W.val)) := by
  obtain ⟨b,γ,hb,hγ,h⟩ := H
  obtain ⟨K,β,hK,hβ,Hlate⟩ := uniform_long_tangent R b γ hb hγ h
  obtain ⟨E,hE,Hearly⟩ := early_pair_bound R
  let C := 1+max K E
  have hc : 0 < C := by dsimp [C]; linarith only [le_max_left K E,hK]
  refine ⟨C,β,hc,hβ,?_⟩
  intro T V W hV hW t
  let τ := timeNNReal t
  have ht : τ ≤ T := t.property.2
  rw [height_endpoint_prefix ht V t rfl,height_endpoint_prefix ht W t rfl]
  let N := h2N2 (h3D1ToH2 (V.val-W.val))
  have hN : 0 ≤ N := h2N2_nonneg _
  have hExp : 1 ≤ Real.exp (β*t.val) := Real.one_le_exp (mul_nonneg hβ t.property.1)
  have he : E ≤ C := by dsimp [C]; linarith only [le_max_right K E]
  have hk : K ≤ C := by dsimp [C]; linarith only [le_max_left K E]
  by_cases hτ : τ ≤ 4
  · exact (Hearly τ hτ V W hV hW).trans (mul_le_mul_of_nonneg_right
      (he.trans (le_mul_of_one_le_right hc.le hExp)) hN)
  · apply pair_mean_value τ (terminalTime τ) W V (C*Real.exp (β*t.val)*N)
    intro x hx
    let A := affineHeight W V x
    let Δ := (⟨V.val,V.property⟩ : RealH3Data)-⟨W.val,W.property⟩
    have hr := affine_slope_radius W V R hW hV x ⟨hx.1,hx.2.le⟩
    obtain ⟨Z,hZ,HZ⟩ := Hlate τ (le_of_not_ge hτ) (h3ToH1 A.val) A.property hr (slopeTraceH3 Δ)
    have hdir : ‖slopeTraceH3 Δ‖ ≤ N := by
      change ‖h1D1 (h3ToH1 (V.val-W.val))‖ ≤ _
      rw [h1D1_h3ToH1]
      exact (norm_h2ToL2_le _).trans (norm_le_h2N2 _)
    exact ⟨Z,hZ,HZ.trans (mul_le_mul (mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le) hdir
      (norm_nonneg _) (mul_nonneg hc.le (Real.exp_pos _).le))⟩

end KS.Stability