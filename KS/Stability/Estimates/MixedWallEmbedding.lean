import KS.Stability.JointWalls.WallTransferPairing
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- Only the part of the mother outside the child has to vanish. An inherited
wall imposes no cutoff condition on its exterior. -/
def MixedWallSupport (lc dc lm dm : ℝ) (f : C(ℝ,ℝ)) : Prop :=
  ∀ x ∈ Ioc lm (lm+dm),x ∉ Ioc lc (lc+dc) → f ((x-lc)/dc)=0

theorem MixedWallSupport.mul {lc dc lm dm : ℝ} {f : C(ℝ,ℝ)}
    (h : MixedWallSupport lc dc lm dm f) (g : C(ℝ,ℝ)) : MixedWallSupport lc dc lm dm (f*g) :=
  fun x hx hy => by simp only [ContinuousMap.mul_apply,h x hx hy,zero_mul]

theorem mixed_wall_coordinate_on_supported (lc dc lm dm : ℝ) (hc : 0<dc) (hm : 0<dm)
    (hn : Ioc lc (lc+dc) ⊆ Ioc lm (lm+dm)) (f : C(ℝ,ℝ)) (H : MixedWallSupport lc dc lm dm f) :
    wallCoordinateTransfer lc dc lm dm (cellRestrict f)=cellRestrict (wallForwardC lc dc lm dm f) := by
  let g := wallForwardC lc dc lm dm f
  have he : wallEmbedding lm dm (cellRestrict g)=wallEmbedding lc dc (cellRestrict f) := by
    rw [wall_embedding_on_continuous lm dm hm,wall_embedding_on_continuous lc dc hc]
    apply Lp.ext
    filter_upwards [(wall_extend_memLp lm dm g).coeFn_toLp,(wall_extend_memLp lc dc f).coeFn_toLp] with x hx hy
    change wallRaw lm dm g x=wallExtendFun lm dm g x at hx
    change wallRaw lc dc f x=wallExtendFun lc dc f x at hy
    rw [hx,hy]
    by_cases h : x ∈ Ioc lm (lm+dm)
    · rw [wallExtendFun,indicator_of_mem h]
      change (Real.sqrt dm)⁻¹*((Real.sqrt dm*(Real.sqrt dc)⁻¹)*f ((lm+dm*((x-lm)/dm)-lc)/dc))=_
      have eqn : (lm+dm*((x-lm)/dm)-lc)/dc=(x-lc)/dc := by congr 1; field_simp [hm.ne']; ring
      rw [eqn]
      by_cases k : x ∈ Ioc lc (lc+dc)
      · rw [wallExtendFun,indicator_of_mem k]; field_simp [(Real.sqrt_pos.mpr hm).ne']
      · simp [wallExtendFun,k,H x h k]
    · have h' : x ∉ Ioc lc (lc+dc) := fun hx => h (hn hx)
      simp [wallExtendFun,h,h']
  apply ext_inner_right ℝ
  intro u
  rw [wall_coordinate_pair,← he,wall_embedding_inner lm dm hm]
end KS.Stability