import KS.Stability.FiniteIntervals.ProtectedHLSlowHeight
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Fixed unit-mass density on [-1,1]. Its first three boundary traces vanish. -/
noncomputable def rayKernel (z : ℝ) : ℝ := (35/32)*(1-z^2)^3
private noncomputable def kprim (z : ℝ) := (35/32)*(z-z^3+3*z^5/5-z^7/7)
theorem ray_kernel_mass : (∫ z in (-1:ℝ)..1,rayKernel z)=1 := by
  have H (z : ℝ) : HasDerivAt kprim (rayKernel z) z := by
    let h := hasDerivAt_id z
    have H := (((h.sub (h.pow 3)).add (((h.pow 5).const_mul 3).div_const 5)).sub ((h.pow 7).div_const 7)).const_mul (35/32)
    apply H.congr_deriv
    dsimp [rayKernel]; ring
  have hc : Continuous rayKernel := by unfold rayKernel; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => H x) (hc.intervalIntegrable ..)]
  norm_num [kprim]
theorem ray_kernel_pos {z : ℝ} (hz : z∈Icc (-1:ℝ) 1) : 0≤rayKernel z := by
  have h := mul_nonneg (sub_nonneg.mpr hz.2) (show 0≤1+z by linarith only [hz.1])
  have : 0≤1-z^2 := by nlinarith only [h]
  unfold rayKernel
  positivity
private theorem integrate_by_parts {f g f' g' : ℝ → ℝ}
    (hf : ∀ z,HasDerivAt f (f' z) z) (hg : ∀ z,HasDerivAt g (g' z) z)
    (cf : Continuous f') (cg : Continuous g') (hl : f (-1)=0) (hr : f 1=0) :
    (∫ z in (-1:ℝ)..1,f z*g' z)= -(∫ z in (-1:ℝ)..1,f' z*g z) := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (continuous_iff_continuousAt.mpr (fun z => (hf z).continuousAt)).continuousOn
    (continuous_iff_continuousAt.mpr (fun z => (hg z).continuousAt)).continuousOn
    (fun z _ => hf z) (fun z _ => hg z) (cf.intervalIntegrable ..) (cg.intervalIntegrable ..),hl,hr]
  ring
theorem ray_kernel_transfer (g : ℝ → ℝ) (hg : ContDiff ℝ 4 g) :
    let k := rayKernel
    (∫ z in (-1:ℝ)..1,k z*deriv g z)= -(∫ z in (-1:ℝ)..1,deriv k z*g z) ∧
    (∫ z in (-1:ℝ)..1,k z*iteratedDeriv 3 g z)= -(∫ z in (-1:ℝ)..1,iteratedDeriv 3 k z*g z) := by
  intro k
  have ck : ContDiff ℝ 4 k := by unfold k rayKernel; fun_prop
  have ib (i j : ℕ) (hi : i<3) (hj : j<3)
      (hl : iteratedDeriv i k (-1)=0) (hr : iteratedDeriv i k 1=0) :
      (∫ z in (-1:ℝ)..1,iteratedDeriv i k z*iteratedDeriv (j+1) g z)=
        -(∫ z in (-1:ℝ)..1,iteratedDeriv (i+1) k z*iteratedDeriv j g z) := by
    simp only [iteratedDeriv_succ] 
    apply integrate_by_parts _ _ _ _ hl hr
    · exact fun z => (((contDiff_nat_iff_iteratedDeriv (n := 4)).mp ck).2 i (by omega) z).hasDerivAt
    · exact fun z => (((contDiff_nat_iff_iteratedDeriv (n := 4)).mp hg).2 j (by omega) z).hasDerivAt
    · rw [←iteratedDeriv_succ]; exact ck.continuous_iteratedDeriv _ (by exact_mod_cast (show i+1≤4 by omega))
    · rw [←iteratedDeriv_succ]; exact hg.continuous_iteratedDeriv _ (by exact_mod_cast (show j+1≤4 by omega))
  have first : deriv k=fun z : ℝ => -(210/32)*z*(1-z^2)^2 := by
    funext z
    have dz := (hasDerivAt_const z (1:ℝ)).sub ((hasDerivAt_id z).pow 2)
    have H := ((dz.pow 3).const_mul (35/32)).deriv
    change deriv (fun z : ℝ => (35/32)*(1-z^2)^3) z=_
    exact H.trans (by dsimp; ring)
  have second : iteratedDeriv 2 k=fun z : ℝ => -(210/32)*((1-z^2)^2-4*z^2*(1-z^2)) := by
    funext z
    rw [iteratedDeriv_succ (n := 1),iteratedDeriv_one,first]
    have dz := (hasDerivAt_const z (1:ℝ)).sub ((hasDerivAt_id z).pow 2)
    have H := (((hasDerivAt_id z).const_mul (-(210/32))).mul (dz.pow 2)).deriv
    exact H.trans (by dsimp; ring)
  have ends (i : ℕ) (hi : i<3) : iteratedDeriv i k (-1)=0 ∧ iteratedDeriv i k 1=0 := by
    interval_cases i <;> norm_num [iteratedDeriv_zero,iteratedDeriv_one,first,second,k,rayKernel]
  have h (i j : ℕ) (hi : i<3) (hj : j<3) := ib i j hi hj (ends i hi).1 (ends i hi).2
  constructor
  · simpa only [Nat.zero_add,iteratedDeriv_zero,iteratedDeriv_one] using h 0 0 (by decide) (by decide)
  · have H := h 0 2 (by decide) (by decide)
    rw [h 1 1 (by decide) (by decide),h 2 0 (by decide) (by decide)] at H
    simpa only [iteratedDeriv_zero,neg_neg] using H
end KS.Stability