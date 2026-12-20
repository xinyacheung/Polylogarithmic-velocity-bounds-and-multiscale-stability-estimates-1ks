import KS.Stability.PhysicalSpace.LinearizedHeightKernelMeasure
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal

namespace KS.Stability

private noncomputable def heightUnitBump (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : ℝ) :=
  ⟨ε/2, ε, half_pos hε, half_lt_self hε⟩

private theorem heightUnitBump_integral_pos (ε : ℝ) (hε : 0 < ε) :
    0 < ∫ y : ℝ, heightUnitBump ε hε y := by
  let g := heightUnitBump ε hε
  have hi : Integrable (g : ℝ → ℝ) volume :=
    g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  refine (integral_pos_iff_support_of_nonneg g.nonneg' hi).mpr ?_
  rw [g.support_eq]
  exact Metric.measure_ball_pos volume _ hε

private theorem heightUnitBump_complex_support (ε : ℝ) (hε : 0 < ε) :
    HasCompactSupport (fun y : ℝ => ((heightUnitBump ε hε y / ∫ x, heightUnitBump ε hε x : ℝ) : ℂ)) := by
  obtain ⟨K, hK, hz⟩ := exists_compact_iff_hasCompactSupport.mpr (heightUnitBump ε hε).hasCompactSupport
  refine exists_compact_iff_hasCompactSupport.mp ⟨K, hK, fun y hy => ?_⟩
  rw [hz y hy, zero_div, Complex.ofReal_zero]
/-- A real, smooth, nonnegative, unit-mass kernel of prescribed physical
radius, realized as an actual complex Schwartz function. -/
noncomputable def physicalLinearizedHeightMollifier (ε : ℝ) (hε : 0 < ε) : Schwartz :=
  (heightUnitBump_complex_support ε hε).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp ((heightUnitBump ε hε).contDiff.div_const _))

theorem physicalLinearizedHeightMollifier_spec (ε : ℝ) (hε : 0 < ε) :
    let ρ := physicalLinearizedHeightMollifier ε hε
    HasCompactSupport (ρ : ℝ → ℂ) ∧ (∀ y, (ρ y).im = 0) ∧
      (∀ y, 0 ≤ (ρ y).re) ∧ (∫ y, (ρ y).re) = 1 ∧
      ∀ y, ε < |y| → (ρ y).re = 0 := by
  dsimp only
  let g := heightUnitBump ε hε
  let m := ∫ x : ℝ, g x
  have hm : 0 < m := heightUnitBump_integral_pos ε hε
  have hRe (y : ℝ) : (physicalLinearizedHeightMollifier ε hε y).re = g y / m :=
    Complex.ofReal_re _
  refine ⟨heightUnitBump_complex_support ε hε, fun _ => Complex.ofReal_im _, ?_, ?_, ?_⟩
  · intro y
    rw [hRe]
    exact div_nonneg g.nonneg hm.le
  · simp_rw [hRe, div_eq_mul_inv, integral_mul_const, show (∫ x : ℝ, g x) = m from rfl,
      mul_inv_cancel₀ hm.ne']
  · intro y hy
    rw [hRe]
    have hdist : g.rOut ≤ dist y 0 := by
      rw [Real.dist_eq, sub_zero]
      exact hy.le
    rw [g.zero_of_le_dist hdist, zero_div]


end KS.Stability
