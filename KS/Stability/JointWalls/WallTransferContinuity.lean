import KS.Stability.JointWalls.WallTransferPairing
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.Sequences

open Set Filter MeasureTheory Metric
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

theorem contraction_family_dense_continuous {X E F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : X → E →L[ℝ] F) (hb : ∀ t z,‖A t z‖ ≤ ‖z‖) (D : Set E) (hd : Dense D)
    (hc : ∀ z ∈ D,Continuous (fun t => A t z)) (z : E) :
    Continuous (fun t => A t z) := by
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (hd z)
  have H : TendstoUniformly (fun n t => A t (u n)) (fun t => A t z) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with n hn
    intro t
    rw [dist_comm,dist_eq_norm,← map_sub]
    exact (hb t (u n-z)).trans_lt (by simpa only [dist_eq_norm] using hn)
  exact H.continuous (Eventually.of_forall (fun n => hc (u n) (hu n))).frequently

theorem contraction_family_joint_continuous {X E F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : X → E →L[ℝ] F) (hb : ∀ t z,‖A t z‖ ≤ ‖z‖)
    (hc : ∀ z,Continuous (fun t => A t z)) : Continuous (fun p : X × E => A p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hε2 : 0<ε/2 := half_pos hε
  have ht := Metric.continuousAt_iff'.mp (((hc p.2).comp (continuous_fst (X := X) (Y := E))).continuousAt (x := p)) (ε/2) hε2
  have hz := Metric.continuousAt_iff'.mp ((continuous_snd (X := X) (Y := E)).continuousAt (x := p)) (ε/2) hε2
  filter_upwards [ht,hz] with q hq hqz
  change dist (A q.1 p.2) (A p.1 p.2)<ε/2 at hq
  have hdist : dist (A q.1 q.2) (A q.1 p.2) ≤ dist q.2 p.2 := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact hb q.1 _
  exact (dist_triangle _ (A q.1 p.2) _).trans_lt (by linarith)

/-- One compact positive-width wall family. Continuity suffices for the
measurability result; affine/C¹ walls are special cases. -/
structure NestedWallFamily (T : ℝ≥0) where
  childLeft : C(TimeInterval T,ℝ)
  childWidth : C(TimeInterval T,ℝ)
  motherLeft : C(TimeInterval T,ℝ)
  motherWidth : C(TimeInterval T,ℝ)
  child_pos : ∀ t,0<childWidth t
  mother_pos : ∀ t,0<motherWidth t
  nested : ∀ t,Ioc (childLeft t) (childLeft t+childWidth t) ⊆
    Ioc (motherLeft t) (motherLeft t+motherWidth t)

namespace NestedWallFamily
variable {T : ℝ≥0} (W : NestedWallFamily T)

noncomputable def forward (t : TimeInterval T) : CellL2 →L[ℝ] CellL2 :=
  wallCoordinateTransfer (W.childLeft t) (W.childWidth t) (W.motherLeft t) (W.motherWidth t)

noncomputable def reverse (t : TimeInterval T) : CellL2 →L[ℝ] CellL2 :=
  ContinuousLinearMap.adjoint (W.forward t)

theorem forward_bound (t : TimeInterval T) (z : CellL2) : ‖W.forward t z‖ ≤ ‖z‖ := by
  let E := wallEmbedding (W.motherLeft t) (W.motherWidth t)
  have he : ‖E‖ ≤ 1 := E.opNorm_le_bound zero_le_one (fun x => by
    simpa only [one_mul] using (wall_embedding_norm _ _ (W.mother_pos t) x).le)
  have he' : ‖ContinuousLinearMap.adjoint E‖ ≤ 1 := by simpa using he
  let y := wallEmbedding (W.childLeft t) (W.childWidth t) z
  change ‖ContinuousLinearMap.adjoint E y‖ ≤ ‖z‖
  refine ((ContinuousLinearMap.adjoint E).le_opNorm y).trans ?_
  exact (mul_le_mul_of_nonneg_right he' (norm_nonneg y)).trans
    (by simpa only [one_mul] using (wall_embedding_norm _ _ (W.child_pos t) z).le)

theorem forward_opNorm (t : TimeInterval T) : ‖W.forward t‖ ≤ 1 :=
  (W.forward t).opNorm_le_bound zero_le_one (fun z => by simpa only [one_mul] using W.forward_bound t z)

theorem reverse_opNorm (t : TimeInterval T) : ‖W.reverse t‖ ≤ 1 := by
  simpa [reverse] using W.forward_opNorm t

theorem reverse_bound (t : TimeInterval T) (z : CellL2) : ‖W.reverse t z‖ ≤ ‖z‖ := by
  refine ((W.reverse t).le_opNorm z).trans ?_
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (W.reverse_opNorm t) (norm_nonneg z)

theorem forward_continuous_smooth (f : C(ℝ,ℝ)) (h0 : f 0=0) (h1 : f 1=0) :
    Continuous (fun t => W.forward t (cellRestrict f)) := by
  let F : TimeInterval T × ℝ → ℝ := fun p =>
    wallMotherC (W.childLeft p.1) (W.childWidth p.1) (W.motherLeft p.1) (W.motherWidth p.1) f p.2
  have hd := W.childWidth.continuous.comp (continuous_fst (Y := ℝ))
  have hm := W.motherWidth.continuous.comp (continuous_fst (Y := ℝ))
  have hl := W.childLeft.continuous.comp (continuous_fst (Y := ℝ))
  have hml := W.motherLeft.continuous.comp (continuous_fst (Y := ℝ))
  have hi := hd.sqrt.inv₀ (fun p => (Real.sqrt_pos.mpr (W.child_pos p.1)).ne')
  have ha := ((hml.add (hm.mul continuous_snd)).sub hl).div hd (fun p => (W.child_pos p.1).ne')
  have hF : Continuous F := (hm.sqrt.mul hi).mul ((wallClampedC f).continuous.comp ha)
  obtain ⟨G,hG⟩ := cell_curve ⟨F,hF⟩
  have he : (fun t => W.forward t (cellRestrict f))=G := by
    funext t
    rw [forward,wall_coordinate_on_continuous _ _ _ _ (W.child_pos t) (W.mother_pos t) (W.nested t) f h0 h1]
    apply Lp.ext
    exact (cell_restrict_ae _).trans (hG t).symm
  rw [he]
  exact G.continuous

/-- Adjoint continuity is proved independently from the explicit pullback,
not inferred from strong continuity of forward operators. -/
theorem reverse_continuous_test (g : C(ℝ,ℝ)) :
    Continuous (fun t => W.reverse t (cellRestrict g)) := by
  let F : TimeInterval T × ℝ → ℝ := fun p =>
    wallCrossTest (W.childLeft p.1) (W.childWidth p.1) (W.motherLeft p.1) (W.motherWidth p.1) g p.2
  have hd := W.childWidth.continuous.comp (continuous_fst (Y := ℝ))
  have hm := W.motherWidth.continuous.comp (continuous_fst (Y := ℝ))
  have hl := W.childLeft.continuous.comp (continuous_fst (Y := ℝ))
  have hml := W.motherLeft.continuous.comp (continuous_fst (Y := ℝ))
  have hi := hd.sqrt.inv₀ (fun p => (Real.sqrt_pos.mpr (W.child_pos p.1)).ne')
  have hj := hm.sqrt.inv₀ (fun p => (Real.sqrt_pos.mpr (W.mother_pos p.1)).ne')
  have ha := ((hl.add (hd.mul continuous_snd)).sub hml).div hm (fun p => (W.mother_pos p.1).ne')
  have hF : Continuous F := ((hd.mul hi).mul hj).mul (g.continuous.comp ha)
  obtain ⟨G,hG⟩ := cell_curve ⟨F,hF⟩
  have he : (fun t => W.reverse t (cellRestrict g))=G := by
    funext t
    rw [reverse,forward,wall_coordinate_adjoint_on_continuous _ _ _ _
      (W.child_pos t) (W.mother_pos t) (W.nested t)]
    apply Lp.ext
    exact (cell_restrict_ae _).trans (hG t).symm
  rw [he]
  exact G.continuous

theorem forward_continuous (z : CellL2) : Continuous (fun t => W.forward t z) := by
  apply contraction_family_dense_continuous W.forward W.forward_bound
    (smoothClamped : Set CellL2) clamped_smooth_dense _ z
  intro x hx
  obtain ⟨f,hf,h0,h1,_,_,he⟩ := hx
  let g : C(ℝ,ℝ) := ⟨f,hf.continuous⟩
  have hx : x=cellRestrict g := Lp.ext (he.symm.trans (cell_restrict_ae g).symm)
  rw [hx]
  exact W.forward_continuous_smooth g h0 h1

theorem reverse_continuous (z : CellL2) : Continuous (fun t => W.reverse t z) := by
  apply contraction_family_dense_continuous W.reverse W.reverse_bound
    (range cellRestrict) cell_restrict_dense _ z
  rintro x ⟨g,rfl⟩
  exact W.reverse_continuous_test g

theorem forward_joint : Continuous (fun p : TimeInterval T × CellL2 => W.forward p.1 p.2) :=
  contraction_family_joint_continuous W.forward W.forward_bound W.forward_continuous

theorem reverse_joint : Continuous (fun p : TimeInterval T × CellL2 => W.reverse p.1 p.2) :=
  contraction_family_joint_continuous W.reverse W.reverse_bound W.reverse_continuous

end NestedWallFamily
end KS.Stability
