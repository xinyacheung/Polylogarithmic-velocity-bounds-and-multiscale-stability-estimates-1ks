import KS.Stability.PhysicalSpace.SlopePhysicalCommutator
open MeasureTheory Set SchwartzMap
open scoped NNReal
namespace KS.Stability

/-- A slice bound with the actual rough L² input, for pairing the signed
commutator against the derivative of the energy test. -/
theorem slope_commutator_slice (U : ℝ → ℝ) (K : ℝ≥0) (hU : LipschitzWith K U)
    (z : L2) (ρ : Schwartz) (ε : ℝ) (hp : ∀ r, 0 ≤ (ρ r).re)
    (hm : (∫ r, (ρ r).re)=1) (hs : ∀ r, ε < |r| → (ρ r).re=0) :
    let C := centeredLinearizedHeightDriftError ρ U (fun x => (z x).re)
    Integrable (fun x => (C x)^2) volume ∧ (∫ x, (C x)^2) ≤ ((K:ℝ)*ε)^2*‖z‖^2 := by
  intro C
  let ν := centeredHeightKernelMeasure ρ
  let : IsProbabilityMeasure ν := centeredHeightKernelMeasure_probability ρ hp hm
  let g := fun x => (z x).re
  have hg : Integrable (fun x => (g x)^2) volume := (Complex.reCLM.comp_memLp z).integrable_sq
  have H := real_drift_average_commutator_l2 ν (centeredHeightKernelMeasure_ae_radius ρ hs) U g hU
    (Complex.continuous_re.measurable.comp (Lp.stronglyMeasurable z).measurable) hg
  have he (x : ℝ) : (∫ r, (U x-U (x-r))*g (x-r) ∂ν) = C x :=
    centeredHeightKernelMeasure_commutator ρ hp U g x
  dsimp only at H
  simp_rw [he] at H
  have hnorm : (∫ x,(g x)^2) ≤ ‖z‖^2 := by
    rw [l2_norm_sq_eq_integral]
    apply integral_mono hg (Lp.memLp z).norm.integrable_sq
    intro x
    change (g x)^2 ≤ ‖z x‖^2
    rw [← sq_abs (g x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  exact ⟨H.1,H.2.trans (mul_le_mul_of_nonneg_left hnorm (sq_nonneg _))⟩

end KS.Stability
