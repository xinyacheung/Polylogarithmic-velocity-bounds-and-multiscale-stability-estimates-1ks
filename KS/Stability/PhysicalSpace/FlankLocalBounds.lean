import KS.Stability.PhysicalSpace.TwoFlankWeight

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

/-- All differentiated kernels vanish off the same closed sampling flank. -/
theorem physicalFlankKernel_jet_support (r : ℝ) (hr : r ≠ 0) (n : ℕ) {y : ℝ}
    (hy : r⁻¹*y ∉ Icc (1 : ℝ) 2) :
    schwartzDerivative n (physicalFlankKernel r hr) y = 0 := by
  let G : Set ℝ := {x | r⁻¹*x ∉ Icc (1 : ℝ) 2}
  have hG : IsOpen G := isClosed_Icc.isOpen_compl.preimage (continuous_const.mul continuous_id)
  induction n generalizing y with
  | zero =>
    change physicalFlankKernel r hr y = 0
    exact (physicalFlankKernel_spec r hr).2.2.2.2 y hy
  | succ n ih =>
    rw [show (schwartzDerivative (n+1) (physicalFlankKernel r hr) y) =
      iteratedDeriv (n+1) (physicalFlankKernel r hr : ℝ → ℂ) y from
        congrFun (schwartzDerivative_coe (n+1) (physicalFlankKernel r hr)) y,
      iteratedDeriv_succ]
    have he : (iteratedDeriv n (physicalFlankKernel r hr : ℝ → ℂ)) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hG.mem_nhds hy] with z hz
      rw [← congrFun (schwartzDerivative_coe n (physicalFlankKernel r hr)) z]
      exact ih hz
    rw [he.deriv_eq,deriv_const]

private theorem scaled_flank_pairing_bound (r : ℝ) (hr : r ≠ 0) (n : ℕ) (x M : ℝ)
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

/-- At fixed positive time, all spatial jets of an actual physical
sample are controlled by velocity on the sampling flank itself. -/
theorem physicalFlankSample_scaled_spatial_bound (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (r : ℝ) (hr : r ≠ 0) {t : ℝ}
    (ht : 0 < t) (n : ℕ) (x M : ℝ)
    (hU : ∀ y, r⁻¹*(x-y) ∈ Icc (1 : ℝ) 2 → |physicalKSHeightSlope φ hφ t y| ≤ M) :
    |iteratedDeriv n (fun z => physicalKSFlankSample φ hφ
      (centeredLinearizedHeightKernel (physicalFlankKernel r hr) z) t) x| ≤
      M*(|r|⁻¹)^n*(∫ u, |(schwartzDerivative n unitFlankKernel u).re|) := by
  rw [((physicalKSFlankSample_spatial_jets φ hφ (physicalFlankKernel r hr)
    (physicalFlankKernel_spec r hr).1 ht n).2)]
  change |∫ y, (centeredLinearizedHeightKernel
    (schwartzDerivative n (physicalFlankKernel r hr)) x y).re*
      physicalKSHeightSlope φ hφ t y| ≤ _
  simp_rw [centeredLinearizedHeightKernel_apply]
  exact scaled_flank_pairing_bound r hr n x M _ hU

/-- The spatially differentiated flux in the same sampling equation
costs only the square of the amplitude on that flank. -/
theorem physicalFlankSample_scaled_flux_bound (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (r : ℝ) (hr : r ≠ 0) {t : ℝ}
    (x M : ℝ) (hU : ∀ y, r⁻¹*(x-y) ∈ Icc (1 : ℝ) 2 →
      |physicalKSHeightSlope φ hφ t y| ≤ M) :
    |∫ y, (deriv (physicalFlankKernel r hr : ℝ → ℂ) (x-y)).re*
      (physicalKSHeightSlope φ hφ t y)^2| ≤
      M^2*|r|⁻¹*(∫ u, |(schwartzDerivative 1 unitFlankKernel u).re|) := by
  have h := scaled_flank_pairing_bound r hr 1 x (M^2)
    (fun y => (physicalKSHeightSlope φ hφ t y)^2) (fun y hy => by
      rw [abs_of_nonneg (sq_nonneg _),← sq_abs (physicalKSHeightSlope φ hφ t y)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hU y hy) 2)
  simpa only [schwartzDerivative_coe,iteratedDeriv_one,pow_one] using h


end KS.Stability
