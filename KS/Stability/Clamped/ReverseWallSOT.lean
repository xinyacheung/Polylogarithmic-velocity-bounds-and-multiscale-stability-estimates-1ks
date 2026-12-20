import KS.Stability.Clamped.ReverseWallDifference
import KS.Stability.JointWalls.WallTransferContinuity

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

theorem nested_fixed_cut_joint {T : ℝ≥0} (F : NestedWallFamily T)
    (θ : ℝ → TimeInterval T) (hθ : Continuous θ) (q : C(ℝ,ℝ)) :
    Continuous (fun p : ℝ × CellL2 => F.forward (θ p.1) (cellMulC q p.2)) := by
  have ht : Continuous (fun p : ℝ × CellL2 => θ p.1) := hθ.comp continuous_fst
  have hz : Continuous (fun p : ℝ × CellL2 => cellMulC q p.2) :=
    (cellMulC q).continuous.comp continuous_snd
  have H := F.forward_joint.comp (ht.prodMk hz)
  change Continuous (fun p : ℝ × CellL2 => F.forward (θ p.1) (cellMulC q p.2)) at H
  exact H
/-- A compact positive nested wall slab admits a jointly continuous global
extension of its fixed-cutoff action. Equality is asserted only on that slab. -/
theorem fixed_cut_wall_continuous_extension (lm lc dm dc : C(ℝ,ℝ))
    (A B : ℝ) (hAB : A≤B)
    (hpos : ∀ t ∈ Icc A B,0<dm t ∧ 0<dc t)
    (hsub : ∀ t ∈ Icc A B,Ioc (lc t) (lc t+dc t) ⊆ Ioc (lm t) (lm t+dm t))
    (q : C(ℝ,ℝ)) :
    ∃ K : ℝ → CellL2 → CellL2,
      Continuous (fun p : ℝ × CellL2 => K p.1 p.2) ∧
      ∀ r ∈ Icc A B,∀ z : CellL2,K r z=fixedCutWallOperator lm lc dm dc q r z := by
  let S : ℝ≥0 := ⟨B-A,sub_nonneg.mpr hAB⟩
  let shift : C(TimeInterval S,ℝ) :=
    ⟨fun t => A+t.val,continuous_const.add continuous_subtype_val⟩
  have hs (t : TimeInterval S) : A+t.val ∈ Icc A B := by
    have hl := t.property.1
    have hu := t.property.2
    change t.val≤B-A at hu
    constructor <;> linarith
  let F : NestedWallFamily S := {
    childLeft := lc.comp shift
    childWidth := dc.comp shift
    motherLeft := lm.comp shift
    motherWidth := dm.comp shift
    child_pos := fun t => (hpos _ (hs t)).2
    mother_pos := fun t => (hpos _ (hs t)).1
    nested := fun t => hsub _ (hs t) }
  let θ := fun r : ℝ => projIcc 0 S.val S.property (r-A)
  have hθ : Continuous θ := continuous_projIcc.comp (continuous_id.sub continuous_const)
  let K : ℝ → CellL2 → CellL2 := fun r z => F.forward (θ r) (cellMulC q z)
  have hj : Continuous (fun p : ℝ × CellL2 => K p.1 p.2) :=
    nested_fixed_cut_joint F θ hθ q
  refine ⟨K,hj,?_⟩
  intro r hr z
  have ht : r-A ∈ Icc (0:ℝ) S.val := by
    change 0≤r-A ∧ r-A≤B-A
    constructor <;> linarith [hr.1,hr.2]
  have he : A+(θ r).val=r := by
    dsimp only [θ]
    rw [projIcc_of_mem S.property ht]
    ring
  change wallCoordinateTransfer (lc (A+(θ r).val)) (dc (A+(θ r).val))
    (lm (A+(θ r).val)) (dm (A+(θ r).val)) (cellMulC q z)=_
  rw [he]
  rfl

end KS.Stability



