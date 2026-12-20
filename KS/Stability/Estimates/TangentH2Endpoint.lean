import KS.H3ContinuousDependence
open scoped NNReal
namespace KS.Stability

noncomputable def endpointH2Bilinear (T : ℝ≥0) (t : TimeInterval T) :
    Trajectory T →L[ℝ] Trajectory T →L[ℝ] H2 := by
  let D := duhamelH2 0 T
  have addL (u v w : Trajectory T) : D (u+v) w t=D u w t+D v w t := by
    apply h2ToL2_injective
    simp only [D,map_add,h2ToL2_duhamelH2,add_apply,ContinuousMap.add_apply]
  have addR (u v w : Trajectory T) : D u (v+w) t=D u v t+D u w t := by
    apply h2ToL2_injective
    simp only [D,map_add,h2ToL2_duhamelH2,ContinuousMap.add_apply]
  have smulL (c : ℝ) (u v : Trajectory T) : D (c • u) v t=c • D u v t := by
    apply h2ToL2_injective
    have he : h2ToL2 (c • D u v t) = c • h2ToL2 (D u v t) := (h2ToL2.restrictScalars ℝ).map_smul c _
    have he' : duhamel 0 T (c • u)=c • duhamel 0 T u := ((duhamel 0 T).restrictScalars ℝ).map_smul c u
    rw [he]; simp only [D,h2ToL2_duhamelH2,he']; rfl
  have smulR (c : ℝ) (u v : Trajectory T) : D u (c • v) t=c • D u v t := by
    apply h2ToL2_injective
    have he : h2ToL2 (c • D u v t) = c • h2ToL2 (D u v t) := (h2ToL2.restrictScalars ℝ).map_smul c _
    have he' : duhamel 0 T u (c • v)=c • duhamel 0 T u v := ((duhamel 0 T u).restrictScalars ℝ).map_smul c v
    rw [he]; simp only [D,h2ToL2_duhamelH2,he']; rfl
  exact LinearMap.mkContinuous₂
    {toFun := fun u => {toFun := fun v => D u v t, map_add' := addR u, map_smul' := fun c v => smulR c u v}
     map_add' := fun u v => LinearMap.ext (addL u v)
     map_smul' := fun c u => LinearMap.ext (smulL c u)}
    (h2EndpointTimeBound 0 T) (fun u v => (norm_le_h2N2 _).trans ((h2N2_duhamelH2_le_on 0 T u v t).trans_eq (mul_assoc _ _ _).symm))

noncomputable local instance : AddCommGroup H2 := (inferInstance : NormedAddCommGroup H2).toAddCommGroup

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
theorem h2_endpoint_deriv (T : ℝ≥0) (t : TimeInterval T)
    (F : ℝ → H2) (u : ℝ → Trajectory T) (x : ℝ) (h : H2) (z : Trajectory T)
    (hf : HasDerivAt F h x) (hu : HasDerivAt u z x) :
    HasDerivAt (fun r => mildH2Trajectory 0 T (F r) (u r) t)
      (evolutionH2 0 (timeNNReal t) h - (duhamelH2 0 T (u x) z t+duhamelH2 0 T z (u x) t)) x := by
  let D := endpointH2Bilinear T t
  have hd₂ := D.hasDerivAt_of_bilinear (fun _ => hu) (fun _ => hu)
  have hl : HasDerivAt (fun r => evolutionH2 0 (timeNNReal t) (F r)) (evolutionH2 0 (timeNNReal t) h) x :=
    ((evolutionH2 0 (timeNNReal t)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x hf
  have he (v w : Trajectory T) : D v w = duhamelH2 0 T v w t := rfl
  simpa only [mildH2Trajectory_apply,he,Pi.sub_def] using hl.sub hd₂

end KS.Stability
