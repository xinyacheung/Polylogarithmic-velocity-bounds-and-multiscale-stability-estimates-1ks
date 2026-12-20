import KS.Stability.Estimates.MovingPhysicalExponentialForm
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- Derivative of the squared physical tilt on an affine chart, after
removing the common scalar exp(2κ(left-ut)). -/
theorem physical_tilt_clock (v e u d κ : ℝ) (hd : 0<d) (p : CellL2) :
    let β := κ*d
    let b := chartRelativeSpeed v e u d
    let w : C(ℝ,ℝ) := ⟨fun y => (2*κ*(v+e*y-u))*Real.exp ((2*β)*y),by fun_prop⟩
    inner ℝ p (cellMulC w p)=
      (2*β)*inner ℝ (cellExp β p) (cellMulC b (cellExp β p)) := by
  intro β b w
  let br : CellCoeffs := ⟨fun y => b y.val,b.continuous.comp continuous_subtype_val⟩
  have he : cellMulC w p=(2*β) • cellExp (2*β) (cellMulC b p) := by
    apply Lp.ext
    filter_upwards [cell_mulC_ae w p,Lp.coeFn_smul (2*β) (cellExp (2*β) (cellMulC b p)),
      cell_mulC_ae (cellExpC (2*β)) (cellMulC b p),cell_mulC_ae b p] with x h₁ h₂ h₃ h₄
    rw [h₁,h₂]
    change _=(2*β)*((cellMulC (cellExpC (2*β)) (cellMulC b p)) x)
    rw [h₃,h₄]
    change 2*κ*(v+e*x-u)*Real.exp (2*β*x)*p x=2*β*(Real.exp (2*β*x)*((v+e*x-u)/d*p x))
    dsimp [β]
    field_simp [hd.ne']

  rw [he,inner_smul_right,← exp_inner]
  have hc : cellExp β (cellMulC b p)=cellMulC b (cellExp β p) :=
    exp_multiplier_comm β br p
  rw [hc]
end KS.Stability
