import KS.Stability.PhysicalSpace.ActualSlopeTangent
import KS.Stability.Estimates.TangentH2Endpoint
open Set
open scoped NNReal
namespace KS.Stability

noncomputable abbrev RealH3Data := realL2Space.comap (h3ToL2.restrictScalars ℝ).toLinearMap

noncomputable def slopeTraceH3 : RealH3Data →L[ℝ] realL2Space :=
  (((h1D1.comp h3ToH1).restrictScalars ℝ).comp RealH3Data.subtypeL).codRestrict _ (fun V => h1D1_star_fixed _ V.property)

noncomputable def affineHeight (V W : RealH3) (x : ℝ) : RealH3Data :=
  (⟨V.val,V.property⟩ : RealH3Data)+x • ((⟨W.val,W.property⟩ : RealH3Data)-⟨V.val,V.property⟩)

noncomputable local instance : AddCommGroup H2 := (inferInstance : NormedAddCommGroup H2).toAddCommGroup
noncomputable local instance : AddCommGroup H3 := (inferInstance : NormedAddCommGroup H3).toAddCommGroup

private theorem affine_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v d : E) (x : ℝ) :
    HasDerivAt (fun r : ℝ => v+r • d) d x := by
  simpa only [id_eq,one_smul] using (((hasDerivAt_id x).smul_const d).const_add v)

private theorem affine_trace_deriv (V W : RealH3) (x : ℝ) :
    let v : RealH3Data := ⟨V.val,V.property⟩
    let w : RealH3Data := ⟨W.val,W.property⟩
    HasDerivAt (fun r => slopeTraceH3 (affineHeight V W r)) (slopeTraceH3 (w-v)) x := by
  intro v w
  simp only [affineHeight,map_add,map_smul]
  exact affine_deriv _ _ x

private theorem affine_h2_deriv (V W : RealH3) (x : ℝ) :
    HasDerivAt (fun r => h3D1ToH2 (affineHeight V W r).val) (h3D1ToH2 (W.val-V.val)) x := by
  let L := h3D1ToH2.restrictScalars ℝ
  change HasDerivAt (fun r => L (V.val+r • (W.val-V.val))) (L (W.val-V.val)) x
  have he (r : ℝ) : L (V.val+r • (W.val-V.val))=L V.val+r • L (W.val-V.val) :=
    (L.map_add ..).trans (congrArg (L V.val+·) (L.map_smul r _))
  simp only [he]
  exact affine_deriv _ _ x

private theorem affine_flow_deriv (T : ℝ≥0) (V W : RealH3) (x : ℝ) :
    let A := affineHeight V W
    let Δ := (⟨W.val,W.property⟩ : RealH3Data)-⟨V.val,V.property⟩
    HasDerivAt (fun r => slopeDataMap T (slopeTraceH3 (A r)))
      (slopeU (h3ToH1 (A x).val) (A x).property 0 T (slopeTraceH3 Δ)) x := by
  intro A Δ
  let g := fun r => slopeTraceH3 (A r)
  have hu : HasFDerivAt (slopeDataMap T) (slopeU (h3ToH1 (A x).val) (A x).property 0 T) (g x) :=
    actual_slope_tangent (h3ToH1 (A x).val) (A x).property T
  exact hu.comp_hasDerivAt (f := g) x (affine_trace_deriv V W x)

set_option backward.isDefEq.respectTransparency false in
theorem affine_height_tangent (T : ℝ≥0) (t : TimeInterval T) (V W : RealH3) (x : ℝ) :
    let A := affineHeight V W
    let Δ := (⟨W.val,W.property⟩ : RealH3Data)-⟨V.val,V.property⟩
    let Φ := fun r => (⟨(A r).val,(A r).property⟩ : RealH3)
    let Y := fun r => h3D1ToH2 (finiteH3HeightSolutionMap T (Φ r) t)
    ∃ Z : H2, HasDerivAt Y Z x ∧ h2ToL2 Z =
      slopeU (h3ToH1 (A x).val) (A x).property 0 T (slopeTraceH3 Δ) t := by
  intro A Δ Φ Y
  let u := fun r => slopeDataMap T (slopeTraceH3 (A r))
  let z := slopeU (h3ToH1 (A x).val) (A x).property 0 T (slopeTraceH3 Δ)
  have hu : HasDerivAt u z x := affine_flow_deriv T V W x
  let F := fun r => h3D1ToH2 (A r).val
  have hf : HasDerivAt F (h3D1ToH2 (W.val-V.val)) x := affine_h2_deriv V W x
  have hY : Y=fun r => mildH2Trajectory 0 T (F r) (u r) t := funext (fun r => h3D1ToH2_finiteH3HeightSolutionMap T (Φ r) t)
  have hd := h2_endpoint_deriv T t F u x _ _ hf hu
  rw [← hY] at hd
  refine ⟨_,hd,?_⟩
  have hid : (fun r => h2ToL2 (Y r)) = fun r => u r t := funext (fun r => h2ToL2_h3D1ToH2_finiteH3HeightSolutionMap T (Φ r) t)
  have h₁ := (h2ToL2.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x hd
  change HasDerivAt (fun r => h2ToL2 (Y r)) _ x at h₁
  rw [hid] at h₁
  let E : Trajectory T →L[ℝ] L2 := ContinuousMap.evalCLM ℝ t
  have hv := HasFDerivAt.comp_hasDerivAt (l := (E : Trajectory T → L2)) (l' := E) (f := u) x E.hasFDerivAt hu
  exact h₁.unique hv

end KS.Stability