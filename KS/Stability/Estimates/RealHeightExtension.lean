import KS.Stability.HeightFiniteStability
import KS.Semigroup.H2LinearSmoothing
import Mathlib.Analysis.Normed.Operator.Extend

open MeasureTheory Filter
open scoped Topology NNReal
namespace KS.Stability

def realL2Space : Submodule ℝ L2 where
  carrier := {u | star u = u}
  zero_mem' := by change star (0 : L2) = 0; rw [← conjugationL2_apply,map_zero]
  add_mem' := by
    intro a b ha hb
    change star (a+b) = a+b
    rw [← conjugationL2_apply,map_add,conjugationL2_apply,conjugationL2_apply,show star a = a from ha,show star b = b from hb]
  smul_mem' := by
    intro r u hu
    change star (r • u) = r • u
    rw [star_real_smul_L2,show star u = u from hu]

noncomputable def realHeightTrace : (realL2Space.comap (h1ToL2.restrictScalars ℝ).toLinearMap) →ₗ[ℝ] realL2Space :=
  ((h1ToL2.restrictScalars ℝ).toLinearMap.comp (realL2Space.comap (h1ToL2.restrictScalars ℝ).toLinearMap).subtype).codRestrict _ (fun x => x.property)

theorem dense_real_height_trace : DenseRange realHeightTrace := by
  intro f
  obtain ⟨u,_,hu,hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ≥0)
  let A (n : ℕ) := h1GraphLift (evolution 0 (u n) f.val, evolutionD1 0 (u n) (hu n) f.val)
  have he (n : ℕ) : h1ToL2 (A n) = evolution 0 (u n) f.val :=
    h1ToL2_h1GraphLift _ _ (distribution_derivative_evolution _ _ _ _)
  let a (n : ℕ) : realL2Space.comap (h1ToL2.restrictScalars ℝ).toLinearMap :=
    ⟨A n, by
      change star (h1ToL2 (A n)) = h1ToL2 (A n)
      rw [he]
      exact evolution_star_fixed _ _ _ f.property⟩
  apply mem_closure_of_tendsto (b := atTop) (f := fun n => realHeightTrace (a n))
  · apply tendsto_subtype_rng.mpr
    change Tendsto (fun n => h1ToL2 (A n)) atTop (𝓝 f.val)
    simpa only [he,Function.comp_def] using (tendsto_evolution_zero 0 f.val).comp hlim
  · exact .of_forall fun n => ⟨a n,rfl⟩


theorem extend_real_height_trace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (P : (realL2Space.comap (h1ToL2.restrictScalars ℝ).toLinearMap) →ₗ[ℝ] F)
    (C : ℝ) (h : ∀ a, ‖P a‖ ≤ C*‖realHeightTrace a‖) :
    ∃ U : realL2Space →L[ℝ] F, (∀ a, U (realHeightTrace a) = P a) ∧
      ∀ f, ‖U f‖ ≤ C*‖f‖ :=
  ⟨P.extendOfNorm realHeightTrace,
   LinearMap.extendOfNorm_eq dense_real_height_trace ⟨C,h⟩,
   LinearMap.norm_extendOfNorm_apply_le dense_real_height_trace C h⟩

end KS.Stability