import KS.Stability.PhysicalSpace.LinearizedHeightEnergyRectangleTime

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal
namespace KS.Stability

/-- Static spatial weights multiply both the actual cutoff energy trace
and its true time derivative. Valid at zero elapsed time for positive s. -/
theorem davies_cutoff_time_trace (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) (p : H1) (P : C(TimeInterval T,H1))
    (hP : IsPhysicalLinearizedHeight φ hφ s T p P) (ρ : Schwartz) (χ w : ℝ → ℝ)
    (u v : TimeInterval T) (huv : (u : ℝ) ≤ v) :
    let a := (s : ℝ)+(u : ℝ)
    let c := (s : ℝ)+(v : ℝ)
    let κ := centeredLinearizedHeightKernel ρ
    let Y := fun t x => χ x*linearizedHeightRegularizedValue φ hφ s T p P κ t x
    let S := fun t x => χ x*(linearizedHeightWeakRHS φ hφ s T P (κ x) (t-s)).re
    ∀ᵐ x : ℝ, IntervalIntegrable (fun t => w x*(Y t x*S t x)) volume a c ∧
      (∫ t in a..c, w x*(Y t x*S t x)) = w x*((Y c x)^2/2-(Y a x)^2/2) := by
  dsimp only
  have H := hP.regularized_cutoff_time_trace φ hφ s T hs p P ρ χ u v huv
    (θ := 0) (h := 1) zero_lt_one
  have hz (t : ℝ) : physicalKSHeightWeight φ hφ 1 0 t = fun _ => 0 := by
    funext x; simp [physicalKSHeightWeight]
  simp only [hz,physicalKSHeightWeight,zero_div,zero_mul,neg_zero,Real.exp_zero,one_mul,
    deriv_const',mul_zero,sub_zero,add_zero] at H
  filter_upwards [H] with x hx
  refine ⟨hx.1.const_mul _,?_⟩
  rw [intervalIntegral.integral_const_mul,hx.2]

end KS.Stability