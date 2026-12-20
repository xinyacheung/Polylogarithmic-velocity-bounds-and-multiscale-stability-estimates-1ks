import KS.Stability.Localization.RayKernelMassCost
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- The true averaged residual on an interior ray strip vanishes with
both physical coefficients at each fixed spatial smoothing scale. -/
theorem local_ray_residual_mass :
    ∃ C₁ C₃ : ℝ,0≤C₁ ∧ 0≤C₃ ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p s x₀ r L τ x δ M : ℝ),0<L → 0<s+r^4*(L*τ) → 0<δ → -1≤x-δ → x+δ≤1 →
    let U := finiteProtectedHLSlowVelocity φ hφ p s x₀ r L τ
    (∫ y in (-1:ℝ)..1,(U y)^2)≤M →
    let e := fun z => r^6*physicalKSHeightLinearTerm φ hφ (s+r^4*(L*τ))
      (x₀+r*(L*(x+δ*z))+p*((s+r^4*(L*τ))-s))
    (∫ z in (-1:ℝ)..1,rayKernel z*e z) ≤
      (L^3)⁻¹*(C₃*(2+δ⁻¹*M)/δ^3)+(r^2/L)*(C₁*(2+δ⁻¹*M)/δ) := by
  obtain ⟨C₁,p₁,H₁⟩ := local_ray_kernel_mass_cost 1 (.inl rfl)
  obtain ⟨C₃,p₃,H₃⟩ := local_ray_kernel_mass_cost 3 (.inr rfl)
  refine ⟨C₁,C₃,p₁,p₃,?_⟩
  intro φ hφ p s x₀ r L τ x δ M hL ht hd xl xh U mass e
  let F := fun (j : ℕ) (z : ℝ) => rayKernel z*iteratedDeriv j U (x+δ*z)
  have hc : ContDiff ℝ 4 U := finiteProtectedHLSlowVelocity_space_smooth φ hφ ht
  have K : Continuous rayKernel := by unfold rayKernel; fun_prop
  have cont (j : ℕ) (hj : j≤4) : Continuous (F j) :=
    K.mul ((hc.continuous_iteratedDeriv j (by exact_mod_cast hj)).comp (by fun_prop))
  have sub : (∫ z in (-1:ℝ)..1,(U (x+δ*z))^2)≤δ⁻¹*M := by
    rw [intervalIntegral.integral_comp_add_mul (fun y => (U y)^2) hd.ne' x]
    simp only [smul_eq_mul,mul_neg_one,mul_one,←sub_eq_add_neg]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hd.le)
    exact (intervalIntegral.integral_mono_interval xl (by linarith only [hd]) xh
      (Eventually.of_forall fun _ => sq_nonneg _) ((hc.continuous.pow 2).intervalIntegrable _ _)).trans mass
  have hj₁ := (neg_le_abs _).trans (H₁ U hc x δ _ hd sub)
  have hj₃ := (neg_le_abs _).trans (H₃ U hc x δ _ hd sub)
  rw [pow_one] at hj₁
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