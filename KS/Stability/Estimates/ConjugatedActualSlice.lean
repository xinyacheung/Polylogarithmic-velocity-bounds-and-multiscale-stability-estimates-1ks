import KS.Stability.PhysicalSpace.LayerSpatialConjugation
import KS.Stability.PhysicalSpace.LinearizedHeightWeakJet

open Set Filter MeasureTheory
open scoped NNReal ENNReal BoundedContinuousFunction ContDiff

namespace KS.Stability

/-- At each positive elapsed time the three real spatial derivatives in the
energy are given by the very same height and its H² slope lift. -/
theorem actual_slice (P : H1) (Z : H2) (hZ : h2ToL2 Z = h1D1 P) :
    let W := fun x => (h1Representative P x).re
    ContDiff ℝ 2 W ∧ deriv W = (fun x => (h2Representative0 Z x).re) ∧
    deriv (deriv W) = (fun x => (h2Representative1 Z x).re) ∧
    MemLp W 2 volume ∧ MemLp (deriv W) 2 volume ∧ MemLp (deriv (deriv W)) 2 volume := by
  let W := fun x => (h1Representative P x).re
  let V := fun x => (h2Representative0 Z x).re
  have hw (x : ℝ) : HasDerivAt W (V x) x := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_h1Representative_of_h2ToL2_eq_h1D1 P Z hZ x)
  have he : deriv W = V := funext fun x => (hw x).deriv
  have hV : ContDiff ℝ 1 V := Complex.reCLM.contDiff.comp (contDiff_h2Representative0 Z)
  have hW : ContDiff ℝ 2 W := by
    change ContDiff ℝ ((1 : ℕ∞ω)+1) W
    apply contDiff_succ_iff_deriv.mpr
    exact ⟨fun x => (hw x).differentiableAt,by simp,by rwa [he]⟩
  have he₂ : deriv V = fun x => (h2Representative1 Z x).re := by
    funext x
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_h2Representative0 Z x)).deriv
  have hmem (g : ℝ →ᵇ ℂ) (f : L2) (hg : (g : ℝ → ℂ) =ᵐ[volume] f) :
      MemLp (fun x => (g x).re) 2 volume := by
    apply (Lp.memLp f).norm.mono' (Complex.continuous_re.comp g.continuous).aestronglyMeasurable
    filter_upwards [hg] with x hx
    simpa only [Function.comp_apply,Real.norm_eq_abs,hx] using Complex.abs_re_le_norm (g x)
  change ContDiff ℝ 2 W ∧ deriv W = V ∧ _
  refine ⟨hW,he,?_,hmem _ _ (h1Representative_ae P),?_,?_⟩
  · rw [he,he₂]
  · rw [he]; exact hmem _ _ (h2Representative0_ae Z)
  · change MemLp (deriv (deriv W)) 2 volume
    rw [he,he₂]; exact hmem _ _ (h2Representative1_ae Z)


end KS.Stability
