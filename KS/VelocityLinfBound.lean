import KS.Stability.VelocityBounds.HeightMass
import KS.Stability.VelocityBounds.PrimitiveApproximation
import KS.Stability.VelocityBounds.AmplitudeTransfer
import KS.MildSolutions.PhysicalVelocity

/-! # A uniform logarithmic bound for finite-energy velocities on the real line -/

open MeasureTheory Filter
open scoped NNReal ENNReal
noncomputable section
namespace KS
open Stability Stability.VelocityBounds

/-- One constant works for every real initial velocity in the L² ball of
radius S and all times t > 2. The L∞ norm is the essential supremum for
Lebesgue measure on the line. -/
theorem velocity_linf_log_bound (S : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U₀ : L2) (hu : star U₀ = U₀), ‖U₀‖ ≤ (S : ℝ) →
      ∀ t : ℝ≥0, 2 < (t : ℝ) →
        eLpNorm (physicalVelocity U₀ hu t : ℝ → ℂ) ∞ volume ≤
          ENNReal.ofReal (C * (1 + Real.log (t : ℝ)) ^ (13 : ℕ)) := by
  obtain ⟨C,hC,cap⟩ := physical_slope_pointwise_after_two S
  refine ⟨C,hC,?_⟩
  intro U₀ hu hS t ht
  let f : L2 := (1 / 2 : ℝ) • U₀
  have real : star f = f := by rw [show f = (1 / 2 : ℝ) • U₀ from rfl,star_real_smul_L2,hu]
  have rad : ‖f‖ ≤ (S : ℝ) := by
    change ‖(1 / 2 : ℝ) • U₀‖ ≤ (S : ℝ)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    nlinarith only [hS,norm_nonneg U₀]
  obtain ⟨H,hH,hR,conv⟩ := exists_real_primitive_slope_sequence f real
  let B := C * (1 + Real.log (t : ℝ)) ^ (13 : ℕ)
  have bd (n : ℕ) (x : ℝ) : |physicalKSHeightSlope (H n) (hH n) t x| ≤ B := by
    simpa only [B, ← Real.rpow_natCast, Nat.cast_ofNat] using cap (H n) (hH n) ((hR n).trans rad) t ht x
  have ht₀ : 0 < t := show 0 < (t : ℝ) by linarith
  have ae := physical_amplitude_closed_transfer f real H hH conv t ht₀ B bd
  change eLpNorm (((2 : ℝ) • globalSolution f real t : L2) : ℝ → ℂ) ∞ volume ≤ ENNReal.ofReal B
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  exact eLpNormEssSup_le_of_ae_bound ae

theorem physicalVelocity_real (U₀ : L2) (hu : star U₀ = U₀) (t : ℝ≥0) :
    star (physicalVelocity U₀ hu t) = physicalVelocity U₀ hu t := by
  change star ((2 : ℝ) • globalSolution ((1 / 2 : ℝ) • U₀) _ t) =
    (2 : ℝ) • globalSolution ((1 / 2 : ℝ) • U₀) _ t
  rw [star_real_smul_L2, real_globalSolution]

/-- The physical velocity has the prescribed initial trace, remains real
and is the unique continuous L² solution of the mild equation. The same
bound holds uniformly over the initial velocity ball. -/
theorem velocity_linf_log_bound_unique_mild (S : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U₀ : L2) (hu : star U₀ = U₀), ‖U₀‖ ≤ (S : ℝ) →
      IsPhysicalVelocityMildSolution U₀ (physicalVelocity U₀ hu) ∧
      physicalVelocity U₀ hu 0 = U₀ ∧
      (∀ t, star (physicalVelocity U₀ hu t) = physicalVelocity U₀ hu t) ∧
      (∀ U : C(ℝ≥0, L2), IsPhysicalVelocityMildSolution U₀ U → U = physicalVelocity U₀ hu) ∧
      ∀ t : ℝ≥0, 2 < (t : ℝ) →
        eLpNorm (physicalVelocity U₀ hu t : ℝ → ℂ) ∞ volume ≤
          ENNReal.ofReal (C * (1 + Real.log (t : ℝ)) ^ (13 : ℕ)) := by
  obtain ⟨C, hC, hbound⟩ := velocity_linf_log_bound S
  refine ⟨C, hC, fun U₀ hu hS => ?_⟩
  obtain ⟨hmild, hunique⟩ := physicalVelocity_unique_mild U₀ hu
  exact ⟨hmild, physicalVelocity_initial U₀ hu, physicalVelocity_real U₀ hu, hunique, hbound U₀ hu hS⟩

end KS
