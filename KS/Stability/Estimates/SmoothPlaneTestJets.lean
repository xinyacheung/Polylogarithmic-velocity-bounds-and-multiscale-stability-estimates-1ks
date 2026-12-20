import KS.Stability.Estimates.SmoothSpaceTimeTest
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
abbrev TestPlane := ℝ × ℝ
noncomputable def planeDir (v : TestPlane) (q : TestPlane → ℝ) (z : TestPlane) : ℝ :=
  fderiv ℝ q z v
theorem plane_dir_smooth (v : TestPlane) {q : TestPlane → ℝ} (h : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (planeDir v q) := by
  exact (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
theorem plane_derivatives_commute (v w : TestPlane) {q : TestPlane → ℝ} (h : ContDiff ℝ ∞ q) :
    planeDir v (planeDir w q)=planeDir w (planeDir v q) := by
  have H := h.fderiv_right (m := ∞) (by simp)
  have D (v w : TestPlane) (x : TestPlane) :
      planeDir v (planeDir w q) x=fderiv ℝ (fderiv ℝ q) x v w := by
    unfold planeDir
    rw [fderiv_clm_apply ((H.differentiable (by simp)) x) (differentiableAt_const w)]
    simp
  funext x
  rw [D,D]
  exact (h.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w
theorem plane_test_axes {q : TestPlane → ℝ} (h : ContDiff ℝ ∞ q) (t y : ℝ) :
    HasDerivAt (fun r => q (r,y)) (planeDir (1,0) q (t,y)) t ∧
    HasDerivAt (fun z => q (t,z)) (planeDir (0,1) q (t,y)) y := by
  have H := ((h.differentiable (by simp)) (t,y)).hasFDerivAt
  exact ⟨H.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y)),
    H.comp_hasDerivAt y ((hasDerivAt_const y t).prodMk (hasDerivAt_id y))⟩
theorem smooth_plane_test_jets (q : TestPlane → ℝ) (h : ContDiff ℝ ∞ q) :
    ∃ j w : ℝ → Fin 3 → C(ℝ,ℝ),
    (∀ t y,j t 0 y=q (t,y) ∧ j t 1 y=planeDir (0,1) q (t,y) ∧
      j t 2 y=planeDir (0,1) (planeDir (0,1) q) (t,y) ∧ w t 0 y=planeDir (1,0) q (t,y)) ∧
    (∀ i,Continuous (fun z : ℝ × Icc (0:ℝ) 1 => w z.1 i z.2.val)) ∧
    (∀ t y i,HasDerivAt (fun r => j r i y) (w t i y) t) ∧
    ∀ t,∀ g∈({j t,w t} : Set (Fin 3 → C(ℝ,ℝ))),
      (∀ y,HasDerivAt (g 0) (g 1 y) y) ∧ (∀ y,HasDerivAt (g 1) (g 2 y) y) := by
  let X := planeDir (0,1)
  let A := planeDir (1,0)
  let J : Fin 3 → TestPlane → ℝ := ![q,X q,X (X q)]
  have hs (i : Fin 3) : ContDiff ℝ ∞ (J i) := by
    fin_cases i
    · exact h
    · exact plane_dir_smooth _ h
    · exact plane_dir_smooth _ (plane_dir_smooth _ h)
  let j (t : ℝ) (i : Fin 3) : C(ℝ,ℝ) := ⟨fun y => J i (t,y),(hs i).continuous.comp (continuous_const.prodMk continuous_id)⟩
  let w (t : ℝ) (i : Fin 3) : C(ℝ,ℝ) := ⟨fun y => A (J i) (t,y),
    (plane_dir_smooth _ (hs i)).continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨j,w,fun _ _ => ⟨rfl,rfl,rfl,rfl⟩,fun i => (plane_dir_smooth _ (hs i)).continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)),fun t y i => (plane_test_axes (hs i) t y).1,?_⟩
  intro t g hg
  rcases hg with E | E
  · subst g
    exact ⟨fun y => (plane_test_axes h t y).2,fun y => (plane_test_axes (hs 1) t y).2⟩
  · have eq : g=w t := E
    subst g
    have d (f : TestPlane → ℝ) (hf : ContDiff ℝ ∞ f) (y : ℝ) :
        HasDerivAt (fun z => A f (t,z)) (A (X f) (t,y)) y := by
      have H := (plane_test_axes (plane_dir_smooth (1,0) hf) t y).2
      have he : X (A f) (t,y)=A (X f) (t,y) :=
        congrFun (plane_derivatives_commute (0,1) (1,0) hf) (t,y)
      change HasDerivAt (fun z => A f (t,z)) (X (A f) (t,y)) y at H
      rwa [he] at H
    exact ⟨d q h,d (X q) (hs 1)⟩
end KS.Stability