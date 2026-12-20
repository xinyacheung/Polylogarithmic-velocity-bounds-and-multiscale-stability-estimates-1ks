import KS.Stability.JointWalls.WallTransferActualJets
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}
noncomputable def fixedNestedFamily (lm lc dm dc : C(ℝ,ℝ))
    (hpos : ∀ t ∈ Icc 0 T.val,0<dm t ∧ 0<dc t)
    (hn : ∀ t ∈ Icc 0 T.val,Ioc (lc t) (lc t+dc t) ⊆ Ioc (lm t) (lm t+dm t)) :
    NestedWallFamily T where
  childLeft := ⟨fun t => lc t.val,lc.continuous.comp continuous_subtype_val⟩
  childWidth := ⟨fun t => dc t.val,dc.continuous.comp continuous_subtype_val⟩
  motherLeft := ⟨fun t => lm t.val,lm.continuous.comp continuous_subtype_val⟩
  motherWidth := ⟨fun t => dm t.val,dm.continuous.comp continuous_subtype_val⟩
  child_pos := fun t => (hpos _ t.property).2
  mother_pos := fun t => (hpos _ t.property).1
  nested := fun t => hn _ t.property

noncomputable def fixedNestedCutoff (q dq ddq : C(ℝ,ℝ))
    (hq : ∀ x,HasDerivAt q (dq x) x) (hdq : ∀ x,HasDerivAt dq (ddq x) x) : WallCutoffFamily T where
  test _ := q
  testFirst _ := dq
  testSecond _ := ddq
  value := ContinuousMap.const _ ⟨fun y => q y.val,q.continuous.comp continuous_subtype_val⟩
  first := ContinuousMap.const _ ⟨fun y => dq y.val,dq.continuous.comp continuous_subtype_val⟩
  second := ContinuousMap.const _ ⟨fun y => ddq y.val,ddq.continuous.comp continuous_subtype_val⟩
  value_eq _ := rfl
  first_eq _ := rfl
  second_eq _ := rfl
  deriv _ := hq
  derivFirst _ := hdq
end KS.Stability