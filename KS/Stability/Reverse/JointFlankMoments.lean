import KS.Stability.Reverse.JointCenteredSample
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- All translated positive order Schwartz jets annihilate a constant
background velocity, with the same Lebesgue measure as the convolution. -/
theorem reverse_joint_flank_jet_moment_zero (ρ : Schwartz) (n : ℕ) (hn : 1≤n) (x : ℝ) :
    (∫ y,(schwartzDerivative n ρ (x-y)).re)=0 := by
  let κ := schwartzDerivative n ρ
  change (∫ y,(κ (x-y)).re)=_
  have Ir : (∫ y,(κ y).re)=(∫ y,κ y).re := integral_re κ.integrable
  rw [integral_sub_left_eq_self (fun u : ℝ => (κ u).re) volume x,Ir]
  suffices ∫ y,κ y = 0 by rw [this]; rfl
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  let prev := schwartzDerivative j ρ
  apply integral_eq_zero_of_hasDerivAt_of_integrable (f:=(prev : ℝ → ℂ)) _ κ.integrable prev.integrable
  intro y
  have id : κ y=deriv (prev : ℝ → ℂ) y := by
    change schwartzDerivative (j+1) ρ y=_
    rw [schwartzDerivative_coe,iteratedDeriv_succ,←schwartzDerivative_coe]
  rw [id]; exact prev.differentiableAt.hasDerivAt

theorem reverse_joint_flank_paired_bound (r : ℝ) (hr : r ≠ 0) (n : ℕ) (x M : ℝ)
    (F : ℝ → ℝ)
    (hF : ∀ y, r⁻¹*(x-y) ∈ Icc (1 : ℝ) 2 → |F y| ≤ M) :
    |∫ y, (schwartzDerivative n (physicalFlankKernel r hr) (x-y)).re*F y| ≤
      M*(|r|⁻¹)^n*(∫ u, |(schwartzDerivative n unitFlankKernel u).re|) := by
  let κ := schwartzDerivative n (physicalFlankKernel r hr)
  change |∫ y, (κ (x-y)).re*F y| ≤ _
  have hi : Integrable (fun y => M*|(κ (x-y)).re|) volume := by
    exact ((((centeredLinearizedHeightKernel κ x).integrable (μ := volume)).re.abs).const_mul M).congr
      (Eventually.of_forall fun y => by
        change M*|(centeredLinearizedHeightKernel κ x y).re| = M*|(κ (x-y)).re|
        rw [centeredLinearizedHeightKernel_apply])
  calc
    _ ≤ ∫ y, M*|(κ (x-y)).re| := by
      rw [← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le hi
      apply Eventually.of_forall
      intro y
      rw [Real.norm_eq_abs,abs_mul,mul_comm M]
      by_cases h : r⁻¹*(x-y) ∈ Icc (1 : ℝ) 2
      · exact mul_le_mul_of_nonneg_left (hF y h) (abs_nonneg _)
      · have hk : κ (x-y) = 0 := physicalFlankKernel_jet_support r hr n h
        rw [hk,Complex.zero_re,abs_zero,zero_mul,zero_mul]
    _ = _ := by
      rw [integral_const_mul,integral_sub_left_eq_self (fun u : ℝ => |(κ u).re|) volume x]
      change M*(∫ u, |(schwartzDerivative n (scaleFlankKernel unitFlankKernel r hr) u).re|) = _
      rw [scaleFlankKernel_real_jet_L1,mul_assoc]


end KS.Stability
