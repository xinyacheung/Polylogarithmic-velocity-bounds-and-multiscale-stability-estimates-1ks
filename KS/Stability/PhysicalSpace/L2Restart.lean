import KS.Stability.PhysicalSpace.L2Flow
import KS.Stability.PhysicalSpace.LinearizedHeightRestart

open MeasureTheory
open scoped NNReal
namespace KS.Stability

variable (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (s T : ℝ≥0) (hs : 0 < s)
noncomputable def windowU := (unique_physical_l2_flow φ hφ s T hs).exists.choose

theorem windowU_real (f : realL2Space) (t : TimeInterval T) :
    star (windowU φ hφ s T hs f t) = windowU φ hφ s T hs f t :=
  (unique_physical_l2_flow φ hφ s T hs).exists.choose_spec.2.2 f t

theorem windowU_agrees (a : HeightData) (P : C(TimeInterval T,H1))
    (hP : IsPhysicalLinearizedHeight φ hφ s T a P) (t : TimeInterval T) :
    windowU φ hφ s T hs (realHeightTrace a) t = h1ToL2 (P t) :=
  (unique_physical_l2_flow φ hφ s T hs).exists.choose_spec.1 a P hP t

theorem physical_l2_restart {a b : ℝ≥0} (hab : a+b ≤ T) (f : realL2Space) (t : TimeInterval b) :
    let U := windowU φ hφ s T hs
    let r := shiftTime hab (initialTime b)
    windowU φ hφ (s+a) b (add_pos_of_pos_of_nonneg hs a.property)
      ⟨U f r,windowU_real φ hφ s T hs f r⟩ t = U f (shiftTime hab t) := by
  let U := windowU φ hφ s T hs
  let V := windowU φ hφ (s+a) b (add_pos_of_pos_of_nonneg hs a.property)
  let r := shiftTime hab (initialTime b)
  let F (g : realL2Space) : realL2Space := ⟨U g r,windowU_real φ hφ s T hs g r⟩
  have hF : Continuous F := ((continuous_eval_const r).comp U.continuous).subtype_mk _
  change V (F f) t = U f (shiftTime hab t)
  refine dense_real_height_trace.induction_on f
    (isClosed_eq ((continuous_eval_const t).comp (V.continuous.comp hF))
      ((continuous_eval_const (shiftTime hab t)).comp U.continuous)) ?_
  intro x
  let P := chosenFlow φ hφ s T x
  have hP := chosenFlow_spec φ hφ s T x
  let y : HeightData := ⟨P r,hP.2.1 r⟩
  have hxy : F (realHeightTrace x) = realHeightTrace y :=
    Subtype.ext (windowU_agrees φ hφ s T hs x P hP r)
  rw [hxy]
  exact (windowU_agrees _ _ _ _ _ y _ (hP.shift φ hφ s T _ P hab) t).trans
    (windowU_agrees _ _ _ _ _ x P hP (shiftTime hab t)).symm

end KS.Stability