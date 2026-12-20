import KS.Stability.PhysicalSpace.ActualNestedPairIncrement
import KS.Stability.Estimates.FixedNestedData
import KS.Stability.Clamped.ReverseWallDifference
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}
theorem fixed_nested_transfer_at (lm lc dm dc : C(ℝ,ℝ))
    (hpos : ∀ t ∈ Icc 0 T.val,0<dm t ∧ 0<dc t)
    (hn : ∀ t ∈ Icc 0 T.val,Ioc (lc t) (lc t+dc t) ⊆ Ioc (lm t) (lm t+dm t))
    (q dq ddq : C(ℝ,ℝ)) (hq : ∀ x,HasDerivAt q (dq x) x) (hdq : ∀ x,HasDerivAt dq (ddq x) x)
    (r : ℝ) (hr : r ∈ Icc 0 T.val) :
    nestedPairTransfer (fixedNestedFamily lm lc dm dc hpos hn) (fixedNestedCutoff q dq ddq hq hdq) r
      = fixedCutWallOperator lm lc dm dc q r := by
  unfold nestedPairTransfer
  rw [projIcc_of_mem T.property hr]
  rfl

theorem fixed_nested_transfer_cost (lm lc dm dc : C(ℝ,ℝ))
    (hpos : ∀ t ∈ Icc 0 T.val,0<dm t ∧ 0<dc t)
    (hn : ∀ t ∈ Icc 0 T.val,Ioc (lc t) (lc t+dc t) ⊆ Ioc (lm t) (lm t+dm t))
    (q dq ddq : C(ℝ,ℝ)) (hq : ∀ x,HasDerivAt q (dq x) x) (hdq : ∀ x,HasDerivAt dq (ddq x) x)
    (U Y : ℝ → CellL2) (a b : ℝ) (ha : 0≤a) (hab : a≤b) (hb : b<T.val) :
    let A := nestedPairTransfer (fixedNestedFamily lm lc dm dc hpos hn) (fixedNestedCutoff q dq ddq hq hdq)
    let K := fixedCutWallOperator lm lc dm dc q
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      (∫ r in a..b,inner ℝ ((A (r+h)-A r) (U r)) (Y (r+h))) =
      ∫ r in a..b,inner ℝ ((K (r+h)-K r) (U r)) (Y (r+h)) := by
  intro A K
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hb)] with h hh
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hab] at hr
  have H := fixed_nested_transfer_at lm lc dm dc hpos hn q dq ddq hq hdq
  have H0 : A r=K r := H r ⟨ha.trans hr.1,hr.2.trans hb.le⟩
  have H1 : A (r+h)=K (r+h) := H _ ⟨add_nonneg (ha.trans hr.1) hh.1.le,by linarith only [hr.2,hh.2]⟩
  exact congrArg₂ (fun L R : CellL2 →L[ℝ] CellL2 => inner ℝ ((L-R) (U r)) (Y (r+h))) H1 H0
end KS.Stability