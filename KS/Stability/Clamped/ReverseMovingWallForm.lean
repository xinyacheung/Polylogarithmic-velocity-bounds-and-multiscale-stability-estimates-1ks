import KS.Stability.Clamped.ReverseExponentialForm
import KS.Stability.PhysicalSpace.TiltClock

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

/-- The actual terminal-age sign is opposite to the forward tilt clock.
All affine-wall transport and its half-density reaction cancel together. -/
theorem reverse_chart_transport_cancel {p dp z : CellL2}
    (H : CellZeroTraceJet p dp z) (v e u d β : ℝ) :
    let b := chartRelativeSpeed v e u d
    let br : CellCoeffs := ⟨fun y => b y.val,b.continuous.comp continuous_subtype_val⟩
    let X := cellExp β p
    let q := cellExp (2*β) p
    let dq := cellExp (2*β) dp+(2*β) • q
    inner ℝ p (cellMultiplication br dq)+(e/(2*d))*‖X‖^2-
      β*inner ℝ X (cellMulC b X)=0 := by
  intro b br X q dq
  have h := chart_transport_cancel H v e u d β
  have h1 := exp_drift_identity β br p dp
  have h2 := reverse_exp_drift_identity β br p dp
  change inner ℝ q (cellMulC b dp)+(e/(2*d))*‖X‖^2+
    β*inner ℝ X (cellMulC b X)=0 at h
  change inner ℝ q (cellMulC b dp)=inner ℝ X (cellMulC b (cellExp β dp)) at h1
  change inner ℝ p (cellMultiplication br dq)=
    inner ℝ X (cellMulC b (cellExp β dp+(2*β) • X)) at h2
  simp only [map_add,map_smul,inner_add_right,inner_smul_right] at h2
  linarith only [h,h1,h2]

/-- Actual reverse weak slice on a positive-width affine chart. The
observer speed u need not equal either wall speed. The rate uses only
|U-u|<=k^3 and |physical tilt|<=k, with no wall-speed or q-infinity cost. -/
theorem reverse_moving_physical_exponential_form
    (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (t l d v e u β k : ℝ)
    (hd : 0<d) (hk : 1≤k) (hβ : |β|≤d*k)
    {p dp z : CellL2} (H : CellZeroTraceJet p dp z) (b c : CellCoeffs)
    (hc : ∀ y : Icc (0:ℝ) 1,
      b y=(v+e*y.val-physicalKSHeightSlope φ hφ t (l+d*y.val))/d ∧ c y=e/(2*d))
    (hU : ∀ y : Icc (0:ℝ) 1, |physicalKSHeightSlope φ hφ t (l+d*y.val)-u|≤k^3) :
    let X := cellExp β p
    let Z := cellExp β z+(2*β) • cellExp β dp+β^2 • X
    let q := cellExp (2*β) p
    let dq := cellExp (2*β) dp+(2*β) • q
    let ddq := cellExp (2*β) z+(4*β) • cellExp (2*β) dp+(4*β^2) • q
    (-d⁻¹^4)*inner ℝ z ddq+inner ℝ p
      ((-d⁻¹^2) • ddq+cellMultiplication b dq+cellMultiplication c q)-
      β*inner ℝ X (cellMulC (chartRelativeSpeed v e u d) X)+
      d⁻¹^4/2*‖Z‖^2≤64*k^4*‖X‖^2 := by
  intro X Z q dq ddq
  let w := chartRelativeSpeed v e u d
  let wr : CellCoeffs := ⟨fun y => w y.val,w.continuous.comp continuous_subtype_val⟩
  let b0 := b-wr
  have hb0 (y : Icc (0:ℝ) 1) : b0 y=(u-physicalKSHeightSlope φ hφ t (l+d*y.val))/d := by
    change b y-(v+e*y.val-u)/d=_
    rw [(hc y).1]; ring
  have hb : ‖b0‖≤k^3/d := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro y
    rw [hb0,Real.norm_eq_abs,abs_div,abs_of_pos hd,abs_sub_comm]
    exact div_le_div_of_nonneg_right (hU y) hd.le
  have h0 := reverse_exponential_form_bound H d β k hd hk hβ b0 hb
  change (-d⁻¹^4)*inner ℝ z ddq+inner ℝ p
    ((-d⁻¹^2) • ddq+cellMultiplication b0 dq)+d⁻¹^4/2*‖Z‖^2≤64*k^4*‖X‖^2 at h0
  have hw := reverse_chart_transport_cancel H v e u d β
  change inner ℝ p (cellMultiplication wr dq)+(e/(2*d))*‖X‖^2-
    β*inner ℝ X (cellMulC w X)=0 at hw
  have hbs : b=b0+wr := by dsimp [b0]; abel
  have hc' : c=ContinuousMap.const (Icc (0:ℝ) 1) (e/(2*d)) := by ext y; exact (hc y).2
  have hcm : cellMultiplication c q=(e/(2*d)) • q := by
    rw [hc']; exact mulC_const _ q
  have hx : inner ℝ p q=‖X‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    exact (exp_inner β p p).symm
  have hbapp : cellMultiplication b dq=cellMultiplication b0 dq+cellMultiplication wr dq := by
    rw [hbs,map_add cellMultiplication b0 wr]
    rfl
  rw [hbapp,hcm]
  simp only [inner_add_right,inner_smul_right,hx] at h0 ⊢
  linarith only [h0,hw]

end KS.Stability
