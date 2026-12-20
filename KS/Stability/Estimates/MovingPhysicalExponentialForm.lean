import KS.Stability.Estimates.ChartTransportCancellation
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- On a genuine moving-width KS slice, the sole extra term in the fixed
reference weight is its physical transport derivative. It cancels with
the time derivative of an exponent fixed in the observation frame. -/
theorem moving_physical_exponential_form (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (t : ℝ) (ht : 0<t) (l d v e u β k : ℝ) (hd : 0<d) (hk : 1≤k) (hβ : |β|≤d*k)
    {p dp z : CellL2} (H : CellZeroTraceJet p dp z) (bf cf : CellCoeffs)
    (hc : ∀ y : Icc (0:ℝ) 1,bf y= -(v+e*y.val-physicalKSHeightSlope φ hφ t (l+d*y.val))/d ∧
      cf y=deriv (physicalKSHeightSlope φ hφ t) (l+d*y.val)-e/(2*d))
    (hU : ∀ y : Icc (0:ℝ) 1, |physicalKSHeightSlope φ hφ t (l+d*y.val)-u|≤k^3) :
    let X := cellExp β p
    let Z := cellExp β z+(2*β) • cellExp β dp+β^2 • X
    let q := cellExp (2*β) p
    let dq := cellExp (2*β) dp+(2*β) • q
    let ddq := cellExp (2*β) z+(4*β) • cellExp (2*β) dp+(4*β^2) • q
    (-d⁻¹^4)*inner ℝ z ddq+inner ℝ p ((-d⁻¹^2) • ddq+cellMultiplication bf dq+cellMultiplication cf q)+
      β*inner ℝ X (cellMulC (chartRelativeSpeed v e u d) X)+d⁻¹^4/2*‖Z‖^2≤64*k^4*‖X‖^2 := by
  intro X Z q dq ddq
  let b := chartRelativeSpeed v e u d
  let br : CellCoeffs := ⟨fun y => b y.val,b.continuous.comp continuous_subtype_val⟩
  let b0 := -bf-br
  let cr := ContinuousMap.const (Icc (0:ℝ) 1) (e/(2*d))
  have hrepr (y : Icc (0:ℝ) 1) : b0 y=(u-physicalKSHeightSlope φ hφ t (l+d*y.val))/d := by
    change -(bf y)-(v+e*y.val-u)/d=_
    rw [(hc y).1]; ring
  have hb : ‖b0‖≤k^3/d := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro y
    rw [hrepr,Real.norm_eq_abs,abs_div,abs_of_pos hd,abs_sub_comm]
    exact div_le_div_of_nonneg_right (hU y) hd.le
  have hQ : CellZeroTraceJet q dq ddq := by
    simpa only [show 2*(2*β)=4*β by ring,show (2*β)^2=4*β^2 by ring] using exp_zero_trace_jet H (2*β)
  have he := same_window_physical_integrands_eq φ hφ t ht l d v e hd H hQ bf cf (b0+br) cr (by
    intro y
    refine ⟨(hc y).1,(hc y).2,?_,rfl⟩
    change b0 y+(v+e*y.val-u)/d=_
    rw [hrepr]; ring)
  have hc' : cellMultiplication cr p=(e/(2*d)) • p := mulC_const _ p
  have hx : inner ℝ q p=‖X‖^2 := by
    rw [real_inner_comm p q,← real_inner_self_eq_norm_sq]
    exact (exp_inner β p p).symm
  have hs := chart_transport_cancel H v e u d β
  change inner ℝ q (cellMultiplication br dp)+(e/(2*d))*‖X‖^2+β*inner ℝ X (cellMulC b X)=0 at hs
  have H0 := exp_weak_form_bound H d β k hd hk b0 hb hβ
  change expWeakForm d β b0 p dp z+d⁻¹^4/2*‖Z‖^2≤64*k^4*‖X‖^2 at H0
  change -d⁻¹^4*inner ℝ z ddq-d⁻¹^2*inner ℝ q z+inner ℝ q (cellMultiplication b0 dp)+
    d⁻¹^4/2*‖Z‖^2≤64*k^4*‖X‖^2 at H0
  rw [he,real_inner_comm z ddq,map_add,add_apply,hc']
  simp only [inner_add_right,inner_smul_right,hx]
  linarith only [H0,hs]
end KS.Stability
