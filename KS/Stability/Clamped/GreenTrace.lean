import KS.Stability.Clamped.GreenLower
import Mathlib.Analysis.InnerProductSpace.Adjoint
open Set MeasureTheory
open scoped NNReal InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}
abbrev GreenFamily (T : ℝ≥0) := C(TimeInterval T,CellL2 →L[ℝ] CellL2)
noncomputable def greenForce (A : GreenFamily T) (w : TimeInterval T → CellL2) (r : ℝ) :=
  let t := projIcc 0 T.val T.property r
  (ContinuousLinearMap.adjoint (A t)) (w t)
structure GreenTrace (A : GreenFamily T) (w : TimeInterval T → CellL2) (f : CellL2) : Prop where
  initial : w ⟨0,le_rfl,T.property⟩=f
  weakContinuous : ∀ q, Continuous (fun t => inner ℝ (w t) q)
  bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ t, ‖w t‖ ≤ B
  integrable : ∀ a b,IntervalIntegrable (greenForce A w) volume a b
  equation : ∀ t : TimeInterval T,cellResolvent (w t)-cellResolvent f =
    ∫ r in (0:ℝ)..t.val,greenForce A w r

variable {A : GreenFamily T} {w u : TimeInterval T → CellL2} {f g : CellL2}

theorem GreenTrace.sub (h : GreenTrace A w f) (j : GreenTrace A u g) :
    GreenTrace A (fun t => w t-u t) (f-g) := by
  obtain ⟨B,hB,H⟩ := h.bounded
  obtain ⟨C,hC,J⟩ := j.bounded
  have eqF : greenForce A (fun t => w t-u t) = fun r => greenForce A w r-greenForce A u r := by
    funext r; exact map_sub _ _ _
  refine ⟨by rw [h.initial,j.initial],fun x => ?_,⟨B+C,add_nonneg hB hC,fun t =>
    (norm_sub_le _ _).trans (add_le_add (H t) (J t))⟩,fun a b => ?_,fun t => ?_⟩
  · simpa only [inner_sub_left,Pi.sub_def] using (h.weakContinuous x).sub (j.weakContinuous x)
  · rw [eqF]; exact (h.integrable a b).sub (j.integrable a b)
  · rw [eqF,intervalIntegral.integral_sub (h.integrable ..) (j.integrable ..),← h.equation,← j.equation,map_sub,map_sub]
    abel

theorem GreenTrace.smul (h : GreenTrace A w f) (a : ℝ) :
    GreenTrace A (fun t => a • w t) (a • f) := by
  obtain ⟨B,hB,H⟩ := h.bounded
  have eqF : greenForce A (fun t => a • w t) = fun r => a • greenForce A w r := by
    funext r; exact map_smul _ _ _
  refine ⟨by rw [h.initial],fun x => ?_,⟨‖a‖*B,mul_nonneg (norm_nonneg _) hB,fun t => ?_⟩,
    fun s t => ?_,fun t => ?_⟩
  · simpa only [real_inner_smul_left,Pi.mul_def] using continuous_const.mul (h.weakContinuous x)
  · rw [norm_smul]; exact mul_le_mul_of_nonneg_left (H t) (norm_nonneg _)
  · rw [eqF]; exact (h.integrable s t).smul a
  · rw [eqF,intervalIntegral.integral_smul,← h.equation,map_smul,map_smul,smul_sub]

end KS.Stability