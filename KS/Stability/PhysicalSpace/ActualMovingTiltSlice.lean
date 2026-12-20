import KS.Stability.PhysicalSpace.TiltClock
import KS.Stability.Estimates.ChronologicalPhysicalLaws
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- The compensating time derivative and the curvature charge apply to
the same physical slope trajectory, for one exponent chosen before all slices. -/
theorem actual_moving_tilt_slice {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}
    (W : ClampedEvolution φ hφ s l d v e M f) (hs : 0<s) (hd : ∀ t,0<d t)
    (b c : C(TimeInterval T,CellCoeffs))
    (hc : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,b t y= -(v+e*y.val-physicalKSHeightSlope φ hφ (s+t.val) (l t+d t*y.val))/d t ∧
      c t y=deriv (physicalKSHeightSlope φ hφ (s+t.val)) (l t+d t*y.val)-e/(2*d t))
    (u κ k : ℝ) (hk : 1≤k) (hκ : |κ|≤k)
    (hU : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1, |physicalKSHeightSlope φ hφ (s+t.val) (l t+d t*y.val)-u|≤k^3) :
    let F := globalOperatorForce (explicitCurvatureTimeGenerator d hd b c) W.curvature
    ∀ᵐ r ∂timeMeasure T,
      let t := projIcc 0 T.val T.property r
      let p := W.path t
      let z := W.curvature r
      let dp := cellVolterra z
      let β := κ*d t
      let X := cellExp β p
      let Z := cellExp β z+(2*β) • cellExp β dp+β^2 • X
      let w : C(ℝ,ℝ) := ⟨fun y => (2*κ*(v+e*y-u))*Real.exp ((2*β)*y),by fun_prop⟩
      2*inner ℝ (F r) (cellExp (2*β) z+(4*β) • cellExp (2*β) dp+(4*β^2) • cellExp (2*β) p)+
        inner ℝ p (cellMulC w p)+(d t)⁻¹^4*‖Z‖^2≤128*k^4*‖X‖^2 := by
  intro F
  have hf := (forward_chronological_form φ hφ s l d hd v e M f W b c hc).2
  filter_upwards [hf,clamped_curvature_zero_trace_jet W,time_extend_restrict W.curvature] with r hF hj hcur
  let t := projIcc 0 T.val T.property r
  let β := κ*d t
  let p := W.path t
  have hβ : |β|≤d t*k := by
    rw [show |β|=|κ| * d t by simp [β,abs_mul,abs_of_pos (hd t)],mul_comm (d t) k]
    exact mul_le_mul_of_nonneg_right hκ (hd t).le
  have H := moving_physical_exponential_form φ hφ (s+t.val) (add_pos_of_pos_of_nonneg hs t.property.1)
    (l t) (d t) v e u β k (hd t) hk hβ hj (b t) (c t) (hc t) (hU t)
  have HQ := exp_zero_trace_jet hj (2*β)
  rw [show 2*(2*β)=4*β by ring, show (2*β)^2=4*β^2 by ring] at HQ
  have he := hF _ _ _ HQ
  rw [hcur] at he
  have clock := physical_tilt_clock v e u (d t) κ (hd t) p
  dsimp only at H clock ⊢
  rw [he,clock]
  dsimp only [β,p,t] at *
  linarith only [H]
end KS.Stability