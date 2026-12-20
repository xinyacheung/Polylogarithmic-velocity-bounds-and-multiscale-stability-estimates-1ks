import KS.Stability.Reverse.JointActualWingSampleContrast
open Set MeasureTheory SchwartzMap
namespace KS.Stability

/-- Two endpoint values and the full variation of either signed physical
sampling kernel cost one inverse width, uniformly in its label and interval. -/
theorem reverse_joint_actual_sample_variation :
    ∃ B≥(0:ℝ),∀ {r : ℝ} (rp : r≠0) (z a b : ℝ),a≤b →
    let χ := fun y => (physicalFlankKernel r rp (z-y)).re
    |χ a|+|χ b|+(∫ x in a..b,|deriv χ x|)≤B/|r| := by
  let ρ := unitFlankKernel
  obtain ⟨N,hn⟩ := (isCompact_Icc.image ((Complex.continuous_re.comp ρ.continuous).abs) (s:=Icc (1:ℝ) 2)).bddAbove
  let A := max 0 N
  have ap : 0≤A := le_max_left _ _
  have sup (x : ℝ) : |(ρ x).re|≤A := by
    by_cases h : x∈Icc (1:ℝ) 2
    · exact (hn (mem_image_of_mem _ h)).trans (le_max_right _ _)
    · rw [show ρ x=0 from unitFlankKernel_spec.2.2.2.2 _ h,Complex.zero_re,abs_zero]; exact ap
  let C := ∫ x,|(schwartzDerivative 1 ρ x).re|
  have cp : 0≤C := integral_nonneg (fun _ => abs_nonneg _)
  refine ⟨2*A+C,by positivity,?_⟩
  intro r rp z a b ab χ
  let κ := physicalFlankKernel r rp
  have ar := abs_pos.mpr rp
  have hχ (x : ℝ) : |χ x|≤|r|⁻¹*A := by
    dsimp only [χ,physicalFlankKernel]
    rw [scaleFlankKernel_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      abs_mul,abs_of_pos (inv_pos.mpr ar)]
    exact mul_le_mul_of_nonneg_left (sup _) (inv_nonneg.mpr ar.le)
  have D (x : ℝ) : |deriv χ x|=|(schwartzDerivative 1 κ (z-x)).re| := by
    have H := congrFun (iteratedDeriv_real_part (κ : ℝ→ℂ) (κ.smooth ⊤) 1) (z-x)
    change |deriv (fun y => (fun w : ℝ => (κ w).re) (z-y)) x|=_
    rw [deriv_comp_const_sub (fun w : ℝ => (κ w).re) z x,abs_neg]
    simpa only [schwartzDerivative_coe,iteratedDeriv_one] using congrArg (fun q : ℝ => |q|) H
  have intD : Integrable (fun x => |(schwartzDerivative 1 κ (z-x)).re|) :=
    ((schwartzDerivative 1 κ).integrable (μ:=volume)).re.abs.comp_sub_left z
  have fee : (∫ x in a..b,|deriv χ x|)≤|r|⁻¹*C := by
    simp_rw [D]
    rw [intervalIntegral.integral_of_le ab]
    refine (setIntegral_le_integral intD (Filter.Eventually.of_forall (fun _ => abs_nonneg _))).trans_eq ?_
    rw [integral_sub_left_eq_self (fun q : ℝ => |(schwartzDerivative 1 κ q).re|) volume z]
    simpa [C,κ,ρ,physicalFlankKernel] using scaleFlankKernel_real_jet_L1 unitFlankKernel r rp 1
  rw [div_eq_mul_inv]
  nlinarith only [hχ a,hχ b,fee]
end KS.Stability
