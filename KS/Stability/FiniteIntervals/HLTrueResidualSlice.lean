import KS.Stability.FiniteIntervals.HLTrueKernelCost
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Uniform compact spatial cost of the signed linear residual on each true
ray slice, using only the actual velocity bound on the translated segment. -/
theorem finite_HL_true_residual_slice (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p s x₀ r L τ x δ M : ℝ) (hL : 0<L) (ht : 0<s+r^4*(L*τ)) (hd : 0<δ)
    (cap : ∀ z∈Icc (-1:ℝ) 1, |finiteProtectedHLSlowVelocity φ hφ p s x₀ r L τ (x+δ*z)|≤M) :
    let e := fun z => r^6*physicalKSHeightLinearTerm φ hφ (s+r^4*(L*τ))
      (x₀+r*(L*(x+δ*z))+p*((s+r^4*(L*τ))-s))
    (∫ z in (-1:ℝ)..1,rayKernel z*e z) ≤
      (L^3)⁻¹*(M*rayKernelCost 3/δ^3)+(r^2/L)*(M*rayKernelCost 1/δ) := by
  intro e
  let U := finiteProtectedHLSlowVelocity φ hφ p s x₀ r L τ
  let F := fun (j : ℕ) (z : ℝ) => rayKernel z*iteratedDeriv j U (x+δ*z)
  have hc : ContDiff ℝ 4 U := finiteProtectedHLSlowVelocity_space_smooth φ hφ ht
  have K : Continuous rayKernel := by unfold rayKernel; fun_prop
  have cont (j : ℕ) (hj : j≤4) : Continuous (F j) :=
    K.mul ((hc.continuous_iteratedDeriv j (by exact_mod_cast hj)).comp (by fun_prop))
  have J (j : ℕ) (hj : j=1 ∨ j=3) : -(∫ z in (-1:ℝ)..1,F j z)≤M*rayKernelCost j/δ^j :=
    (neg_le_abs _).trans (ray_kernel_jet_cost U hc x δ M hd cap j hj)
  have hj₁ := J 1 (Or.inl rfl)
  rw [pow_one] at hj₁
  have hj₃ := J 3 (Or.inr rfl)
  let ν := (L^3)⁻¹
  let η := r^2/L
  have eq (z : ℝ) : rayKernel z*e z= (-ν)*F 3 z+(-η)*F 1 z := by
    have H := finiteProtectedHLSlowHeight_linear_residual φ hφ (p := p) (x₀ := x₀) hL ht (x+δ*z)
    change -ν*iteratedDeriv 3 U (x+δ*z)-η*deriv U (x+δ*z)=e z at H
    rw [←H]
    dsimp only [F]; rw [iteratedDeriv_one]; ring
  calc
    _ = ∫ z in (-1:ℝ)..1,(-ν)*F 3 z+(-η)*F 1 z :=
      intervalIntegral.integral_congr (fun z _ => eq z)
    _ = ν*(-(∫ z in (-1:ℝ)..1,F 3 z))+η*(-(∫ z in (-1:ℝ)..1,F 1 z)) := by
      rw [intervalIntegral.integral_add ((cont 3 (by decide)).const_mul (-ν) |>.intervalIntegrable ..)
        ((cont 1 (by decide)).const_mul (-η) |>.intervalIntegrable ..),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hj₃ (by dsimp [ν]; positivity))
      (mul_le_mul_of_nonneg_left hj₁ (by dsimp [η]; positivity))
end KS.Stability