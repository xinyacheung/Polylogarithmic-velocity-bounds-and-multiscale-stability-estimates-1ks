import KS.Stability.Clamped.ExponentialBound
import KS.Stability.Clamped.FixedWeightEnergy

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

/-- A fixed-width Galilean slice of the ORIGINAL forward equation. The
physical adjoint coefficient identity removes the slope potential exactly;
the only background cap used in this estimate is |U-v| ≤ k³ on this cell. -/
theorem physical_exponential_form_bound
    (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (t : ℝ) (ht : 0<t)
    (l d v β k : ℝ) (hd : 0<d) (hk : 1≤k) (hβ : |β|≤d*k)
    {p dp z : CellL2} (H : CellZeroTraceJet p dp z)
    (bf cf : CellCoeffs)
    (hc : ∀ y : Icc (0:ℝ) 1,
      bf y= -(v-physicalKSHeightSlope φ hφ t (l+d*y.val))/d ∧
      cf y=deriv (physicalKSHeightSlope φ hφ t) (l+d*y.val))
    (hU : ∀ y : Icc (0:ℝ) 1,|physicalKSHeightSlope φ hφ t (l+d*y.val)-v|≤k^3) :
    let X := cellExp β p
    let Z := cellExp β z+(2*β) • cellExp β dp+β^2 • X
    let q := cellExp (2*β) p
    let dq := cellExp (2*β) dp+(2*β) • q
    let ddq := cellExp (2*β) z+(4*β) • cellExp (2*β) dp+(4*β^2) • q
    (-d⁻¹^4)*inner ℝ z ddq+inner ℝ p
      ((-d⁻¹^2) • ddq+cellMultiplication bf dq+cellMultiplication cf q)+
      d⁻¹^4/2*‖Z‖^2≤64*k^4*‖X‖^2 := by
  intro X Z q dq ddq
  have htwo : 2*(2*β)=4*β := by ring
  have hsq : (2*β)^2=4*β^2 := by ring
  have HQ : CellZeroTraceJet q dq ddq := by
    simpa only [htwo,hsq] using exp_zero_trace_jet H (2*β)
  have HC : ∀ y : Icc (0:ℝ) 1,
      bf y= -(v+0*y.val-physicalKSHeightSlope φ hφ t (l+d*y.val))/d ∧
      cf y=deriv (physicalKSHeightSlope φ hφ t) (l+d*y.val)-0/(2*d) ∧
      (-bf) y=(v+0*y.val-physicalKSHeightSlope φ hφ t (l+d*y.val))/d ∧
      (0 : CellCoeffs) y=0/(2*d) := by
    intro y
    rcases hc y with ⟨hb,hc⟩
    simp only [zero_mul,add_zero,zero_div,sub_zero,ContinuousMap.neg_apply,ContinuousMap.zero_apply]
    exact ⟨hb,hc,by rw [hb]; ring,trivial⟩
  have HE := same_window_physical_integrands_eq φ hφ t ht l d v 0 hd H HQ bf cf (-bf) 0 HC
  have HB : ‖(-bf)‖≤k^3/d := by
    apply (ContinuousMap.norm_le _ (div_nonneg (pow_nonneg (le_trans zero_le_one hk) _) hd.le)).mpr
    intro y
    simp only [ContinuousMap.neg_apply,(hc y).1,neg_div,neg_neg,Real.norm_eq_abs,abs_div,abs_of_pos hd]
    rw [abs_sub_comm v (physicalKSHeightSlope φ hφ t (l+d*y.val))]
    exact div_le_div_of_nonneg_right (hU y) hd.le
  have HBnd := exp_weak_form_bound H d β k hd hk (-bf) HB hβ
  rw [HE]
  simp only [map_zero,zero_apply,add_zero,inner_add_right,inner_smul_right]
  rw [real_inner_comm z ddq]
  have he : -d⁻¹^4*inner ℝ z ddq+
      (-d⁻¹^2*inner ℝ q z+inner ℝ q (cellMultiplication (-bf) dp))=
      expWeakForm d β (-bf) p dp z := by
    dsimp only [expWeakForm,ddq,q]
    ring
  rw [he]
  exact HBnd

end KS.Stability
