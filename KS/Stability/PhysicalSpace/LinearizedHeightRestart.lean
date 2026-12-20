import KS.Stability.PhysicalSpace.LinearizedHeightPaste
import KS.Stability.PhysicalSpace.LinearizedHeightInverse

open MeasureTheory SchwartzMap
open scoped NNReal

namespace KS.Stability

/-- Subtracting the two true time traces gives the weak equation on every
physical subinterval, including the actual incoming value at its left end. -/
theorem IsPhysicalLinearizedHeight.between (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) (ψ : Schwartz)
    (a t : TimeInterval T) :
    schwartzTestL2 ψ (h1ToL2 (P t)) - schwartzTestL2 ψ (h1ToL2 (P a)) =
      ∫ r : ℝ in (a : ℝ)..(t : ℝ), linearizedHeightWeakRHS φ₀ hφ s T P ψ r := by
  have hc := continuous_linearizedHeightWeakRHS φ₀ hφ s T P ψ
  have hs := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 (a : ℝ)) (hc.intervalIntegrable (μ := volume) (a : ℝ) (t : ℝ))
  have ha := hP.2.2 ψ a
  have ht := hP.2.2 ψ t
  linear_combination ht - ha - hs

/-- An arbitrary translated prefix has the genuine re-started weak law and
the true H¹ trace. It uses no new existence choice. -/
theorem IsPhysicalLinearizedHeight.shift (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P)
    {a b : ℝ≥0} (hab : a + b ≤ T) :
    IsPhysicalLinearizedHeight φ₀ hφ (s + a) b
      (P (shiftTime hab (initialTime b))) (P.comp (shiftTime hab)) := by
  refine ⟨rfl, fun t => hP.2.1 _, ?_⟩
  intro ψ t
  let F := linearizedHeightWeakRHS φ₀ hφ s T P ψ
  let G := linearizedHeightWeakRHS φ₀ hφ (s + a) b (P.comp (shiftTime hab)) ψ
  have h := hP.between φ₀ hφ s T P₀ P ψ (shiftTime hab (initialTime b)) (shiftTime hab t)
  change _ = ∫ r : ℝ in (a : ℝ) + 0..(a : ℝ) + (t : ℝ), F r at h
  change _ = ∫ r : ℝ in 0..(t : ℝ), G r
  rw [ContinuousMap.comp_apply, h]
  calc
    _ = ∫ r : ℝ in 0..(t : ℝ), F ((a : ℝ) + r) :=
      (intervalIntegral.integral_comp_add_left F (a : ℝ)).symm
    _ = _ := by
      apply intervalIntegral.integral_congr_Ioo_of_le t.property.1
      intro r hr
      let q : TimeInterval b := ⟨r, hr.1.le, hr.2.le.trans t.property.2⟩
      change linearizedHeightWeakRHS φ₀ hφ s T P ψ (shiftTime hab q) =
        linearizedHeightWeakRHS φ₀ hφ (s + a) b (P.comp (shiftTime hab)) ψ q
      have htime : s + timeNNReal (shiftTime hab q) = s + a + timeNNReal q := by
        apply Subtype.ext
        change (s : ℝ) + ((a : ℝ) + r) = (s : ℝ) + a + r
        exact (add_assoc _ _ _).symm
      rw [linearizedHeightWeakRHS_at, linearizedHeightWeakRHS_at, htime]
      rfl


end KS.Stability
