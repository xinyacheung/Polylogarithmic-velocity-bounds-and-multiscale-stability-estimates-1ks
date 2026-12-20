import KS.Stability.Clamped.ForwardRawGraphBudget
import KS.Stability.PhysicalSpace.ActualDaviesShellCost
import KS.Stability.Reverse.PhysicalWeightedPair
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem actual_forward_exp_raw_mass (B : C(ℝ,ℝ)) (p : CellL2) :
    ‖ancestorExp B p‖^2=roughCellPair (fun y => Real.exp (2*B y)) p p := by
  rw [←real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  apply integral_congr_ae (μ:=cellMeasure)
  filter_upwards [cell_mulC_ae (ancestorExpC B) p] with y A
  change (ancestorExp B p) y=Real.exp (B y)*p y at A
  change inner ℝ ((ancestorExp B p) y) ((ancestorExp B p) y)=
    Real.exp (2*B y)*(p y*p y)
  rw [Real.inner_apply,A,two_mul,Real.exp_add]
  ring

/-- Conversion uses the raw physical derivatives individually. In particular,
no derivative of the ancestor weight is included in the shell norm. -/
theorem actual_forward_raw_norms_weighted (B : C(ℝ,ℝ)) (p p₁ p₂ : CellL2)
    (w k ℘ : ℝ) (_hw : 0<w) (hk : 1≤k) (h℘ : 192≤℘) :
    let q := fun y => Real.exp (2*B y)
    (childJetNorm w (ancestorExp B p) (ancestorExp B p₁)
        (ancestorExp B p₂))^2/℘ ≤ (k^4*roughCellPair q p p+
      w⁻¹^2*roughCellPair q p₁ p₁+w⁻¹^4*roughCellPair q p₂ p₂)/16 := by
  intro q
  have H := actual_forward_shell_three_norms_budget (‖ancestorExp B p‖)
    (w⁻¹*‖ancestorExp B p₁‖) (w⁻¹^2*‖ancestorExp B p₂‖) k ℘ hk h℘
  rw [mul_pow,mul_pow,←pow_mul,show (2:ℕ)*2=4 by decide] at H
  rw [actual_forward_exp_raw_mass B p,actual_forward_exp_raw_mass B p₁,
    actual_forward_exp_raw_mass B p₂] at H
  change (‖ancestorExp B p‖+‖ancestorExp B p₁‖/w+
     ‖ancestorExp B p₂‖/w^2)^2/℘≤_
  simpa only [div_eq_mul_inv,inv_pow,mul_comm] using H

end KS.Stability
