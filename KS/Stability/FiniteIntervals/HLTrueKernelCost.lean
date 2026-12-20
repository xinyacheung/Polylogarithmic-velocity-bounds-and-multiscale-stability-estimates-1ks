import KS.Stability.FiniteIntervals.HLCompactKernel
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
noncomputable def rayKernelCost (j : ℕ) := ∫ z in (-1:ℝ)..1,|iteratedDeriv j rayKernel z|
/-- A signed spatial integral along a translated family of true feet.
Only the values of the actual slope inside the averaging interval are bounded. -/
theorem ray_kernel_jet_cost (U : ℝ → ℝ) (H : ContDiff ℝ 4 U) (x δ M : ℝ) (hd : 0<δ)
    (hu : ∀ z∈Icc (-1:ℝ) 1, |U (x+δ*z)|≤M) (j : ℕ) (hj : j=1 ∨ j=3) :
    |∫ z in (-1:ℝ)..1,rayKernel z*iteratedDeriv j U (x+δ*z)|≤
      M*rayKernelCost j/δ^j := by
  let g := fun z : ℝ => U (x+δ*z)
  have hc : ContDiff ℝ 4 g := H.comp (by fun_prop)
  have hj₄ : j≤4 := by omega
  have K : ContDiff ℝ 4 rayKernel := by unfold rayKernel; fun_prop
  have ck := K.continuous_iteratedDeriv j (by exact_mod_cast hj₄)
  have cg := H.continuous_iteratedDeriv j (by exact_mod_cast hj₄)
  have trans : (∫ z in (-1:ℝ)..1,rayKernel z*iteratedDeriv j g z)=
      -(∫ z in (-1:ℝ)..1,iteratedDeriv j rayKernel z*g z) := by
    rcases hj with rfl|rfl
    · simpa only [iteratedDeriv_one] using (ray_kernel_transfer g hc).1
    · exact (ray_kernel_transfer g hc).2
  have scaled (z : ℝ) : iteratedDeriv j g z=δ^j*iteratedDeriv j U (x+δ*z) := by
    let W := fun w : ℝ => U (w+x)
    have cW : ContDiff ℝ 4 W := H.comp (by fun_prop)
    have e : g=fun v => W (δ*v) := by funext v; dsimp [g,W]; rw [add_comm]
    rw [e,iteratedDeriv_comp_const_mul (cW.of_le (show (j:ℕ∞ω)≤4 by exact_mod_cast hj₄)) δ]
    dsimp only [W]
    rw [iteratedDeriv_comp_add_const,add_comm]
  have pay : |∫ z in (-1:ℝ)..1,iteratedDeriv j rayKernel z*g z|≤M*rayKernelCost j := by
    apply (intervalIntegral.abs_integral_le_integral_abs (by norm_num : (-1:ℝ)≤1)).trans
    unfold rayKernelCost
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by norm_num) ((ck.mul hc.continuous).abs.intervalIntegrable ..)
      ((continuous_const.mul ck.abs).intervalIntegrable ..)
    intro z hz
    change |iteratedDeriv j rayKernel z*g z|≤M*|iteratedDeriv j rayKernel z|
    rw [abs_mul,mul_comm M]
    exact mul_le_mul_of_nonneg_left (hu z hz) (abs_nonneg _)
  have peel : (∫ z in (-1:ℝ)..1,rayKernel z*iteratedDeriv j g z)=
      δ^j*(∫ z in (-1:ℝ)..1,rayKernel z*iteratedDeriv j U (x+δ*z)) := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro z _
    change rayKernel z*iteratedDeriv j g z=δ^j*(rayKernel z*iteratedDeriv j U (x+δ*z))
    rw [scaled]; ring
  rw [←abs_neg (∫ z in (-1:ℝ)..1,iteratedDeriv j rayKernel z*g z),←trans,peel,abs_mul,abs_of_pos (pow_pos hd _)] at pay
  exact (le_div_iff₀ (pow_pos hd _)).mpr (by simpa only [mul_comm] using pay)
end KS.Stability