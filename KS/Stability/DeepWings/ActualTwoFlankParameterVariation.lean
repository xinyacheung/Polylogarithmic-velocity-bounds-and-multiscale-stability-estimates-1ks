import KS.Stability.DeepWings.ActualSamplePathAC
import KS.Stability.PhysicalSpace.TwoFlankWeight

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- The measured template center and raw amplitude share the two true
flank variation budgets. This is the combination entering the
parameter derivative at a frozen minimizing phase. -/
theorem actual_deep_wing_two_flank_parameter_variation (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) {r a b l u : ℝ} (rp : 0<r)
    (ap : 0<a) (ab : a≤b) (lu : l≤u) (z : ℝ→ℝ) (K : ℝ≥0)
    (zL : LipschitzOnWith K z (Icc a b)) (zr : MapsTo z (Icc a b) (Icc l u)) :
    let A := fun r (hr : r≠0) t=>physicalKSFlankSample φ hφ
      (centeredLinearizedHeightKernel (physicalFlankKernel r hr) (z t)) t
    let m := fun t=>physicalTwoFlankCenter φ hφ r rp t (z t)
    let h := fun t=>physicalTwoFlankHalfJump φ hφ r rp t (z t)
    (∫ t in a..b,|deriv m t|+|deriv h t|)≤
      (∫ t in a..b,|deriv (A r rp.ne') t|)+(∫ t in a..b,|deriv (A (-r) (neg_ne_zero.mpr rp.ne')) t|) := by
  intro A m h
  let L := A r rp.ne'
  let R := A (-r) (neg_ne_zero.mpr rp.ne')
  have lAC : AbsolutelyContinuousOnInterval L a b :=
    actual_deep_wing_sample_path_ac φ hφ r rp.ne' ap ab lu z K zL zr
  have rAC : AbsolutelyContinuousOnInterval R a b :=
    actual_deep_wing_sample_path_ac φ hφ (-r) (neg_ne_zero.mpr rp.ne') ap ab lu z K zL zr
  let C := ((1:ℝ)/2)
  have cAC : AbsolutelyContinuousOnInterval (fun _ : ℝ=>C) a b :=
    (LipschitzWith.const (α:=ℝ) C).lipschitzOnWith.absolutelyContinuousOnInterval
  have mAC : AbsolutelyContinuousOnInterval m a b := by
    simpa only [m,L,R,C,physicalTwoFlankCenter,div_eq_mul_inv,one_div,one_mul,Pi.add_apply] using (lAC.add rAC).fun_mul cAC
  have hAC : AbsolutelyContinuousOnInterval h a b := by
    simpa only [h,L,R,C,physicalTwoFlankHalfJump,div_eq_mul_inv,one_div,one_mul,Pi.sub_apply] using (lAC.sub rAC).fun_mul cAC
  have pay : ∀ᵐ t : ℝ,t∈uIoc a b → |deriv m t|+|deriv h t|≤|deriv L t|+|deriv R t| := by
    filter_upwards [lAC.ae_differentiableAt,rAC.ae_differentiableAt] with t hl hr ht
    have hu := uIoc_subset_uIcc ht
    have dL := (hl hu).hasDerivAt
    have dR := (hr hu).hasDerivAt
    have h₁ := ((dL.fun_add dR).div_const 2).deriv
    have h₂ := ((dL.fun_sub dR).div_const 2).deriv
    change deriv m t=(deriv L t+deriv R t)/2 at h₁
    change deriv h t=(deriv L t-deriv R t)/2 at h₂
    rw [h₁,h₂,abs_div,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    linarith only [abs_add_le (deriv L t) (deriv R t),abs_sub (deriv L t) (deriv R t)]
  have lI := lAC.intervalIntegrable_deriv.abs
  have rI := rAC.intervalIntegrable_deriv.abs
  have int : (∫ t in a..b,|deriv m t|+|deriv h t|)≤∫ t in a..b,|deriv L t|+|deriv R t| := by
    rw [intervalIntegral.integral_of_le ab,intervalIntegral.integral_of_le ab]
    apply integral_mono_ae
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ab).mp
        (mAC.intervalIntegrable_deriv.abs.add hAC.intervalIntegrable_deriv.abs)
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ab).mp (lI.add rI)
    · exact (ae_restrict_iff' measurableSet_Ioc).mpr
        (by simpa only [uIoc_of_le ab] using pay)
  rw [intervalIntegral.integral_add lI rI] at int
  exact int

end KS.Stability
