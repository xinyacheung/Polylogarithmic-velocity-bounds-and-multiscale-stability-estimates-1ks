import KS.Stability.PhysicalSpace.LinearizedHeightActualStrongJetLimit
import KS.Stability.Estimates.UnsmoothedTrace

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ENNReal Topology

namespace KS.Stability

set_option maxHeartbeats 650000 in
/-- Removing the spatial mollifier preserves the trace of the actual
weighted energy, including the initial elapsed endpoint at positive
physical start time. -/
theorem IsPhysicalLinearizedHeight.mollified_energy_trace_tendsto
    (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0) (hs : 0 < s)
    (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) (t : TimeInterval T)
    {h θ : ℝ} (hh : 0 < h) :
    let τ := (s : ℝ)+(t : ℝ)
    let b := physicalKSHeightWeight φ₀ hφ h θ τ
    let ε := fun n : ℕ => (((n : ℝ)+1)⁻¹)
    let ρ := fun n => physicalLinearizedHeightMollifier (ε n) (by dsimp [ε]; positivity)
    let V := fun n => linearizedHeightRegularizedValue φ₀ hφ s T P₀ P
      (centeredLinearizedHeightKernel (ρ n)) τ
    Tendsto (fun n => ∫ x, (Real.exp (-b x)*V n x)^2/2)
      atTop (𝓝 (∫ x, (Real.exp (-b x)*(h1Representative (P t) x).re)^2/2)) := by
  dsimp only
  let τ := (s : ℝ)+(t : ℝ)
  let b := physicalKSHeightWeight φ₀ hφ h θ τ
  let ε := fun n : ℕ => (((n : ℝ)+1)⁻¹)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  let ρ := fun n => physicalLinearizedHeightMollifier (ε n) (hε n)
  let V := fun n => linearizedHeightRegularizedValue φ₀ hφ s T P₀ P
    (centeredLinearizedHeightKernel (ρ n)) τ
  have ht : 0 < τ := add_pos_of_pos_of_nonneg hs t.property.1
  have hh' := actual_unsmoothed_trace φ₀ hφ s T P₀ P hP t ht (θ := θ) hh
  have he : (∫ x, (Real.exp (-b x)*(h1Representative (P t) x).re)^2/2) =
      ∫ x, (Real.exp (-b x)*(h1ToL2 (P t) x).re)^2/2 := by
    apply integral_congr_ae
    filter_upwards [h1Representative_ae (P t)] with x hx
    rw [hx]
  change Tendsto (fun n => ∫ x, (Real.exp (-b x)*V n x)^2/2) atTop
    (𝓝 (∫ x, (Real.exp (-b x)*(h1Representative (P t) x).re)^2/2))
  rw [he]
  exact hh'


end KS.Stability
