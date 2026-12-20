import KS.Stability.Clamped.ReverseMovingWallForm
import KS.Stability.Clamped.ReverseAffineMovingWeight

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

/-- The compensating age-clock term and curvature reserve hold on the
same original reverse trajectory and one full-measure set. -/
theorem reverse_actual_moving_tilt_slice
    {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {g : CellL2}
    (W : ReverseClampedEvolution φ hφ s l d v e M g) (hd : ∀ t,0<d t)
    (b c : C(TimeInterval T,CellCoeffs))
    (hc : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      b t y=(v+e*y.val-physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)
        (l (timeReverse T t)+d (timeReverse T t)*y.val))/d (timeReverse T t) ∧
      c t y=e/(2*d (timeReverse T t)))
    (u κ k : ℝ) (hk : 1≤k) (hκ : |κ|≤k)
    (hU : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      |physicalKSHeightSlope φ hφ (s+t.val) (l t+d t*y.val)-u|≤k^3) :
    let A := explicitCurvatureTimeGenerator (d.comp (timeReverse T))
      (fun t => hd (timeReverse T t)) b c
    let F := globalOperatorForce A W.ageCurvature
    ∀ᵐ r ∂timeMeasure T,
      let t := projIcc 0 T.val T.property r
      let p := W.agePath t
      let z := W.ageCurvature r
      let dp := cellVolterra z
      let β := κ*d (timeReverse T t)
      let X := cellExp β p
      let Z := cellExp β z+(2*β) • cellExp β dp+β^2 • X
      let w : C(ℝ,ℝ) := ⟨fun y => (-2*κ*(v+e*y-u))*Real.exp ((2*β)*y),by fun_prop⟩
      2*inner ℝ (F r) (cellExp (2*β) z+(4*β) • cellExp (2*β) dp+(4*β^2) • cellExp (2*β) p)+
        inner ℝ p (cellMulC w p)+(d (timeReverse T t))⁻¹^4*‖Z‖^2≤128*k^4*‖X‖^2 := by
  intro A F
  have hf := (reverse_physical_jet_bilinear_time_law φ hφ s l d hd v e M g W b c hc).2.2
  filter_upwards [hf,W.toCurvaturePath.zero_trace_jet,global_operator_force_ae A W.ageCurvature]
    with r hF hj hforce
  let t := projIcc 0 T.val T.property r
  let rt := timeReverse T t
  let β := κ*d rt
  let p := W.agePath t
  have hβ : |β|≤d rt*k := by
    rw [show |β|=|κ| *d rt by simp [β,abs_mul,abs_of_pos (hd rt)],mul_comm (d rt) k]
    exact mul_le_mul_of_nonneg_right hκ (hd rt).le
  have H := reverse_moving_physical_exponential_form φ hφ (s+rt.val)
    (l rt) (d rt) v e u β k (hd rt) hk hβ hj (b t) (c t) (hc t) (hU rt)
  have HQ := exp_zero_trace_jet hj (2*β)
  rw [show 2*(2*β)=4*β by ring, show (2*β)^2=4*β^2 by ring] at HQ
  let z := W.ageCurvature r
  let dp := cellVolterra z
  let q0 := cellExp (2*β) p
  let q1 := cellExp (2*β) dp+(2*β) • q0
  let q2 := cellExp (2*β) z+(4*β) • cellExp (2*β) dp+(4*β^2) • q0
  let X := cellExp β p
  let Z := cellExp β z+(2*β) • cellExp β dp+β^2 • X
  have hQ : CellZeroTraceJet q0 q1 q2 := HQ
  have he : inner ℝ (F r) q2 = -(d rt)⁻¹^4*inner ℝ z q2+
      inner ℝ p (-(d rt)⁻¹^2 • q2+cellMultiplication (b t) q1+
        cellMultiplication (c t) q0) := by
    change F r=_ at hforce
    rw [hforce]
    exact hF q0 q1 q2 hQ
  change -(d rt)⁻¹^4*inner ℝ z q2+
      inner ℝ p (-(d rt)⁻¹^2 • q2+cellMultiplication (b t) q1+
        cellMultiplication (c t) q0)-
      β*inner ℝ X (cellMulC (chartRelativeSpeed v e u (d rt)) X)+
      (d rt)⁻¹^4/2*‖Z‖^2≤64*k^4*‖X‖^2 at H
  have clock := physical_tilt_clock v e u (d rt) κ (hd rt) p
  let wplus : C(ℝ,ℝ) := ⟨fun y => (2*κ*(v+e*y-u))*Real.exp ((2*β)*y),by fun_prop⟩
  let wminus : C(ℝ,ℝ) := ⟨fun y => (-2*κ*(v+e*y-u))*Real.exp ((2*β)*y),by fun_prop⟩
  have hw : wminus= -wplus := by
    ext y
    change (-2*κ*(v+e*y-u))*Real.exp ((2*β)*y) = -((2*κ*(v+e*y-u))*Real.exp ((2*β)*y))
    ring
  change inner ℝ p (cellMulC wplus p)=
    2*β*inner ℝ X (cellMulC (chartRelativeSpeed v e u (d rt)) X) at clock
  change 2*inner ℝ (F r) q2+inner ℝ p (cellMulC wminus p)+(d rt)⁻¹^4*‖Z‖^2≤128*k^4*‖X‖^2
  rw [he,hw,mulC_neg,inner_neg_right,clock]
  linarith only [H]

end KS.Stability