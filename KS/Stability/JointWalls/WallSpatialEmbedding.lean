import KS.Stability.JointWalls.WallSpatialIsometry
import Mathlib.Analysis.InnerProductSpace.Adjoint
open Set Filter MeasureTheory
namespace KS.Stability
noncomputable abbrev PhysicalL2 := Lp ℝ 2 (volume : Measure ℝ)
noncomputable def wallRaw (l d : ℝ) : C(ℝ,ℝ) →ₗ[ℝ] PhysicalL2 where
  toFun g := (wall_extend_memLp l d g).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(wall_extend_memLp l d (f+g)).coeFn_toLp,
      Lp.coeFn_add ((wall_extend_memLp l d f).toLp _) ((wall_extend_memLp l d g).toLp _),
      (wall_extend_memLp l d f).coeFn_toLp,(wall_extend_memLp l d g).coeFn_toLp] with x hx ha hf hg
    rw [hx,ha]; simp only [Pi.add_apply,hf,hg]
    by_cases hm : x ∈ Ioc l (l+d) <;> simp [wallExtendFun,hm,mul_add]
  map_smul' a g := by
    apply Lp.ext
    filter_upwards [(wall_extend_memLp l d (a • g)).coeFn_toLp,
      Lp.coeFn_smul a ((wall_extend_memLp l d g).toLp _),(wall_extend_memLp l d g).coeFn_toLp] with x hx ha hg
    simp only [RingHom.id_apply]
    rw [hx,ha]; simp only [Pi.smul_apply,hg]
    by_cases hm : x ∈ Ioc l (l+d) <;> simp [wallExtendFun,hm,smul_eq_mul]; ring

theorem wall_raw_norm (l d : ℝ) (hd : 0<d) (g : C(ℝ,ℝ)) :
    ‖wallRaw l d g‖ = ‖cellRestrict g‖ := by
  let f := wallRaw l d g
  have H (x : PhysicalL2) : ‖x‖^2=∫ y : ℝ,(x y)^2 := by
    rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]; simp only [Real.inner_apply,sq]
  have he : (∫ y : ℝ,(f y)^2)=∫ y in (0:ℝ)..1,(g y)^2 := by
    refine Eq.trans (integral_congr_ae ?_) (wall_extend_sq l d hd g)
    filter_upwards [(wall_extend_memLp l d g).coeFn_toLp] with y hy
    exact congrArg (fun z : ℝ => z^2) hy
  have HR : ‖cellRestrict g‖^2=∫ y in (0:ℝ)..1,(g y)^2 := by
    rw [← real_inner_self_eq_norm_sq,cell_inner_from_reps (cell_restrict_ae g).symm (cell_restrict_ae g).symm]
    simp only [sq]
  have E := (H f).trans (he.trans HR.symm)
  exact (sq_eq_sq₀ (norm_nonneg f) (norm_nonneg _)).mp E

noncomputable def wallEmbedding (l d : ℝ) : CellL2 →L[ℝ] PhysicalL2 :=
  (wallRaw l d).extendOfNorm cellRestrict
theorem wall_embedding_on_continuous (l d : ℝ) (hd : 0<d) (g : C(ℝ,ℝ)) :
    wallEmbedding l d (cellRestrict g)=wallRaw l d g :=
  LinearMap.extendOfNorm_eq cell_restrict_dense ⟨1,fun q => by rw [one_mul,wall_raw_norm l d hd q]⟩ g
theorem wall_embedding_norm (l d : ℝ) (hd : 0<d) (x : CellL2) : ‖wallEmbedding l d x‖=‖x‖ := by
  apply cell_restrict_dense.induction_on (p := fun x => ‖wallEmbedding l d x‖=‖x‖) x (isClosed_eq (by fun_prop) continuous_norm)
  intro g; rw [wall_embedding_on_continuous l d hd,wall_raw_norm l d hd]

theorem wall_raw_cross_test (lc dc lm dm : ℝ) (hc : 0<dc)
    (hsub : Ioc lc (lc+dc) ⊆ Ioc lm (lm+dm)) (f g : C(ℝ,ℝ)) :
    inner ℝ (wallRaw lc dc f) (wallRaw lm dm g)=
      inner ℝ (cellRestrict f) (cellRestrict (wallCrossTest lc dc lm dm g)) := by
  rw [MeasureTheory.L2.inner_def,
    cell_inner_from_reps (cell_restrict_ae f).symm
      (cell_restrict_ae (wallCrossTest lc dc lm dm g)).symm]
  refine Eq.trans (integral_congr_ae ?_) (wall_nested_cross_integral lc dc lm dm hc hsub f g)
  filter_upwards [(wall_extend_memLp lc dc f).coeFn_toLp,
    (wall_extend_memLp lm dm g).coeFn_toLp] with x hx hy
  change wallRaw lc dc f x=wallExtendFun lc dc f x at hx
  change wallRaw lm dm g x=wallExtendFun lm dm g x at hy
  simp only [hx,hy,Real.inner_apply]

/-- This pairing is valid for every L² child input, not just smooth paths. -/
theorem wall_embedding_cross_test (lc dc lm dm : ℝ) (hc : 0<dc) (hm : 0<dm)
    (hsub : Ioc lc (lc+dc) ⊆ Ioc lm (lm+dm)) (f : CellL2) (g : C(ℝ,ℝ)) :
    inner ℝ (wallEmbedding lc dc f) (wallEmbedding lm dm (cellRestrict g))=
      inner ℝ f (cellRestrict (wallCrossTest lc dc lm dm g)) := by
  apply cell_restrict_dense.induction_on
    (p := fun f => inner ℝ (wallEmbedding lc dc f)
      (wallEmbedding lm dm (cellRestrict g))=
        inner ℝ f (cellRestrict (wallCrossTest lc dc lm dm g))) f
    (isClosed_eq (by fun_prop) (by fun_prop))
  intro q
  rw [wall_embedding_on_continuous lc dc hc,wall_embedding_on_continuous lm dm hm]
  exact wall_raw_cross_test lc dc lm dm hc hsub q g


theorem wall_embedding_inner (l d : ℝ) (hd : 0<d) (f g : CellL2) :
    inner ℝ (wallEmbedding l d f) (wallEmbedding l d g)=inner ℝ f g := by
  let E : CellL2 →ₗᵢ[ℝ] PhysicalL2 :=
    { toLinearMap := (wallEmbedding l d).toLinearMap
      norm_map' := wall_embedding_norm l d hd }
  exact E.inner_map_map f g

theorem wall_embedding_mother_representative (lc dc lm dm : ℝ) (hc : 0<dc) (hm : 0<dm)
    (hsub : Ioc lc (lc+dc) ⊆ Ioc lm (lm+dm)) (f : C(ℝ,ℝ))
    (h0 : f 0=0) (h1 : f 1=0) :
    wallEmbedding lm dm (cellRestrict (wallMotherC lc dc lm dm f))=
      wallEmbedding lc dc (cellRestrict f) := by
  rw [wall_embedding_on_continuous lm dm hm,wall_embedding_on_continuous lc dc hc]
  apply Lp.ext
  filter_upwards [(wall_extend_memLp lm dm (wallMotherC lc dc lm dm f)).coeFn_toLp,
    (wall_extend_memLp lc dc f).coeFn_toLp] with x hx hy
  change wallRaw lm dm (wallMotherC lc dc lm dm f) x=
    wallExtendFun lm dm (wallMotherC lc dc lm dm f) x at hx
  change wallRaw lc dc f x=wallExtendFun lc dc f x at hy
  rw [hx,hy]
  exact wall_mother_physical_representative lc dc lm dm hc hm hsub f h0 h1 x

end KS.Stability
