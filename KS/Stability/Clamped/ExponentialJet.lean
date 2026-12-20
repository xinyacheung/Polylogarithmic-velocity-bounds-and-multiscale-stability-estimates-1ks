import KS.Stability.Estimates.SameWindowPhysicalCancellation

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

noncomputable def cellExpC (β : ℝ) : C(ℝ,ℝ) :=
  ⟨fun x => Real.exp (β*x),Real.continuous_exp.comp (continuous_const.mul continuous_id)⟩

noncomputable def cellExp (β : ℝ) : CellL2 →L[ℝ] CellL2 :=
  cellMulC (cellExpC β)

theorem mulC_smul (c : ℝ) (q : C(ℝ,ℝ)) (p : CellL2) :
    cellMulC (c • q) p=c • cellMulC q p := by
  apply Lp.ext
  filter_upwards [cell_mulC_ae (c • q) p,cell_mulC_ae q p,
    Lp.coeFn_smul c (cellMulC q p)] with x h1 h2 h3
  simp only [h1,h3,Pi.smul_apply,ContinuousMap.smul_apply,smul_eq_mul,h2,mul_assoc]

theorem exp_derivative (β x : ℝ) :
    HasDerivAt (cellExpC β) ((β • cellExpC β) x) x := by
  simpa only [cellExpC,ContinuousMap.coe_mk,ContinuousMap.smul_apply,smul_eq_mul,mul_comm,id_eq,mul_one]
    using ((hasDerivAt_id x).const_mul β).exp

theorem exp_derivative_second (β x : ℝ) :
    HasDerivAt (β • cellExpC β) ((β^2 • cellExpC β) x) x := by
  simpa only [ContinuousMap.coe_smul,Pi.smul_def,ContinuousMap.smul_apply,smul_eq_mul,pow_two,mul_assoc]
    using (exp_derivative β x).const_mul β

theorem exp_zero_trace_jet {p dp z : CellL2}
    (H : CellZeroTraceJet p dp z) (β : ℝ) :
    CellZeroTraceJet (cellExp β p)
      (cellExp β dp+β • cellExp β p)
      (cellExp β z+(2*β) • cellExp β dp+β^2 • cellExp β p) := by
  simpa only [cellExp,mulC_smul,smul_smul] using
    zero_trace_jet_mul H (cellExpC β) (β • cellExpC β)
      (β^2 • cellExpC β) (exp_derivative β) (exp_derivative_second β)

theorem exp_inner (β : ℝ) (p q : CellL2) :
    inner ℝ (cellExp β p) (cellExp β q)=inner ℝ p (cellExp (2*β) q) := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cell_mulC_ae (cellExpC β) p,
    cell_mulC_ae (cellExpC β) q,
    cell_mulC_ae (cellExpC (2*β)) q] with x hp hq h2
  simp only [Real.inner_apply]
  dsimp only [cellExp] at *
  rw [hp,hq,h2]
  change (Real.exp (β*x)*p x)*(Real.exp (β*x)*q x)=p x*(Real.exp (2*β*x)*q x)
  rw [show 2*β*x=β*x+β*x by ring,Real.exp_add]
  ring

theorem exp_multiplier_comm (β : ℝ) (b : CellCoeffs) (p : CellL2) :
    cellExp β (cellMultiplication b p)=cellMultiplication b (cellExp β p) := by
  apply Lp.ext
  filter_upwards [cell_mulC_ae (cellExpC β) (cellMultiplication b p),
    cell_product_ae b p,cell_product_ae b (cellExp β p),
    cell_mulC_ae (cellExpC β) p] with x h1 h2 h3 h4
  dsimp only [cellExp] at *
  change (cellMulC (cellExpC β) (cellMultiplication b p)) x=(cellProduct b (cellMulC (cellExpC β) p)) x
  rw [h1,h3,h4]
  change _*(cellProduct b p) x=_
  rw [h2]; ring

theorem zero_jet_first_self {p dp z : CellL2}
    (H : CellZeroTraceJet p dp z) : inner ℝ p dp=0 := by
  have h := zero_derivative_jet_pair H.1 H
  have hc := real_inner_comm p dp
  linarith only [h,hc]

theorem zero_jet_interpolation {p dp z : CellL2}
    (H : CellZeroTraceJet p dp z) : ‖dp‖^2≤‖z‖*‖p‖ := by
  have h := (two_zero_jets_second_pair H H).1
  rw [real_inner_self_eq_norm_sq] at h
  have k := neg_le_abs (inner ℝ p z)
  have j := abs_real_inner_le_norm p z
  nlinarith only [h,k,j]

end KS.Stability
