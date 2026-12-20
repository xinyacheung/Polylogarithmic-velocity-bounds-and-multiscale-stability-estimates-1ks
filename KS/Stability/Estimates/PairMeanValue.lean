import KS.Stability.Estimates.AffineHeightTangent
import Mathlib.Analysis.Calculus.MeanValue
open Set
open scoped NNReal
namespace KS.Stability

theorem affine_slope_radius (V W : RealH3) (R : ℝ≥0)
    (hV : ‖h1D1 (h3ToH1 V.val)‖ ≤ (R:ℝ)) (hW : ‖h1D1 (h3ToH1 W.val)‖ ≤ (R:ℝ))
    (x : ℝ) (hx : x ∈ Icc 0 1) :
    ‖slopeTraceH3 (affineHeight V W x)‖ ≤ (R:ℝ) := by
  let v : RealH3Data := ⟨V.val,V.property⟩
  let w : RealH3Data := ⟨W.val,W.property⟩
  have he : affineHeight V W x = (1-x) • v+x • w := by
    change v+x • (w-v) = _
    rw [sub_smul,one_smul,smul_sub]; abel
  rw [he,map_add,map_smul,map_smul]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hx.2),Real.norm_of_nonneg hx.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left hV (sub_nonneg.mpr hx.2))
    (mul_le_mul_of_nonneg_left hW hx.1)).trans_eq (by ring)

theorem pair_mean_value (T : ℝ≥0) (t : TimeInterval T) (V W : RealH3) (C : ℝ)
    (H : ∀ x ∈ Ico (0:ℝ) 1,
      let A := affineHeight V W x
      let Δ := (⟨W.val,W.property⟩ : RealH3Data)-⟨V.val,V.property⟩
      ∃ Z : H2, h2ToL2 Z = slopeU (h3ToH1 A.val) A.property 0 T (slopeTraceH3 Δ) t ∧ h2N2 Z ≤ C) :
    h2N2 (h3D1ToH2 (finiteH3HeightSolutionMap T W t)-h3D1ToH2 (finiteH3HeightSolutionMap T V t)) ≤ C := by
  let A := affineHeight V W
  let Φ := fun r => (⟨(A r).val,(A r).property⟩ : RealH3)
  let Y := fun r => h3D1ToH2 (finiteH3HeightSolutionMap T (Φ r) t)
  let Z := fun x => (affine_height_tangent T t V W x).choose
  have hZ (x : ℝ) := (affine_height_tangent T t V W x).choose_spec
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun x => h2Jphys (Y x))
    (f' := fun x => h2Jphys (Z x)) (C := C) (fun x _ =>
      ((h2Jphys.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x (hZ x).1).hasDerivWithinAt)
    (by
      intro x hx
      obtain ⟨Q,hQ,hb⟩ := H x hx
      have he : Z x=Q := h2ToL2_injective ((hZ x).2.trans hQ.symm)
      rw [he]; exact hb)
  have he₀ : Φ 0=V := by apply Subtype.ext; simp [Φ,A,affineHeight]
  have he₁ : Φ 1=W := by apply Subtype.ext; simp [Φ,A,affineHeight]
  change ‖h2Jphys (Y 1) - h2Jphys (Y 0)‖ ≤ C at hh
  simpa only [Y,he₁,he₀,h2N2,map_sub] using hh

end KS.Stability