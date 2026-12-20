import KS.Stability.JointWalls.WallTransferContinuity
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- Nested coordinate extension represents the very same physical L² input
for every datum, including discontinuous cell restrictions. -/
theorem nested_physical_embedding (lc dc lm dm : ℝ) (hc : 0<dc) (hm : 0<dm)
    (hn : Ioc lc (lc+dc) ⊆ Ioc lm (lm+dm)) (z : CellL2) :
    wallEmbedding lm dm (wallCoordinateTransfer lc dc lm dm z)=wallEmbedding lc dc z := by
  have hs : IsClosed {u | wallEmbedding lm dm (wallCoordinateTransfer lc dc lm dm u)=wallEmbedding lc dc u} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine (closure_minimal (s := (smoothClamped : Set CellL2)) ?_ hs) (clamped_smooth_dense z)
  intro x hx
  change wallEmbedding lm dm (wallCoordinateTransfer lc dc lm dm x)=wallEmbedding lc dc x
  obtain ⟨f,hf,h0,h1,_,_,he⟩ := hx
  let g : C(ℝ,ℝ) := ⟨f,hf.continuous⟩
  have H : x=cellRestrict g := Lp.ext (he.symm.trans (cell_restrict_ae g).symm)
  rw [H,wall_coordinate_on_continuous lc dc lm dm hc hm hn g h0 h1]
  exact wall_embedding_mother_representative lc dc lm dm hc hm hn g h0 h1

theorem nested_coordinate_isometry (lc dc lm dm : ℝ) (hc : 0<dc) (hm : 0<dm)
    (hn : Ioc lc (lc+dc) ⊆ Ioc lm (lm+dm)) (z w : CellL2) :
    inner ℝ (wallCoordinateTransfer lc dc lm dm z) (wallCoordinateTransfer lc dc lm dm w)=inner ℝ z w := by
  rw [← wall_embedding_inner lm dm hm,nested_physical_embedding lc dc lm dm hc hm hn,
    nested_physical_embedding lc dc lm dm hc hm hn,wall_embedding_inner lc dc hc]

theorem nested_reverse_forward (lc dc lm dm : ℝ) (hc : 0<dc) (hm : 0<dm)
    (hn : Ioc lc (lc+dc) ⊆ Ioc lm (lm+dm)) (z : CellL2) :
    let A := wallCoordinateTransfer lc dc lm dm
    (ContinuousLinearMap.adjoint A) (A z)=z := by
  intro A
  apply ext_inner_left ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact nested_coordinate_isometry lc dc lm dm hc hm hn w z
end KS.Stability