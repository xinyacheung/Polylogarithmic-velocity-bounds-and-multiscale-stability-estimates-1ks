import KS.Stability.FiniteIntervals.HLTrueKernelCost
import KS.Stability.Localization.FixedKernelSpatialPair
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- The averaged linear term along an interior translated ray uses the
square mass on that ray strip. In particular no pointwise slope cap
is required on the hyperbolic scale. -/
theorem local_ray_kernel_mass_cost (j : ℕ) (hj : j=1 ∨ j=3) :
    ∃ D : ℝ,0≤D ∧ ∀ (U : ℝ→ℝ),ContDiff ℝ 4 U → ∀ x δ M : ℝ,0<δ →
    (∫ z in (-1:ℝ)..1,(U (x+δ*z))^2)≤M →
    |∫ z in (-1:ℝ)..1,rayKernel z*iteratedDeriv j U (x+δ*z)|≤D*(2+M)/δ^j := by
  have K : ContDiff ℝ 4 rayKernel := by unfold rayKernel; fun_prop
  have ck := K.continuous_iteratedDeriv j (by exact_mod_cast (show j≤4 by omega))
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image (K:=Icc (-1:ℝ) 1) ck.abs.continuousOn
  let D := max 0 B
  have hdD : 0≤D := le_max_left ..
  refine ⟨D,hdD,?_⟩
  intro U H x δ M hd mass
  let g := fun z : ℝ => U (x+δ*z)
  have hc : ContDiff ℝ 4 g := H.comp (by fun_prop)
  have hj₄ : j≤4 := by omega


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
  have P := local_fixed_kernel_spatial_pair g (iteratedDeriv j rayKernel) (fun _ => 0) D M hc.continuous.continuousOn ck continuous_const hdD
    (fun z hz => by rw [sub_zero]; exact (hB ⟨z,hz,rfl⟩).trans (le_max_right ..)) mass
  have pay : |∫ z in (-1:ℝ)..1,iteratedDeriv j rayKernel z*g z|≤D*(2+M) := by simpa only [zero_mul,intervalIntegral.integral_zero,sub_zero] using P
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