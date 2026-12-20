import KS.Stability.PhysicalSpace.ConservativeL2
import KS.Stability.Estimates.CompensatedBlockFlow
import Mathlib.Analysis.Normed.Operator.Banach

open Set
open scoped NNReal
namespace KS.Stability

/-- Bounded real-linear solution operator on each finite physical window,
including rough initial slopes which have no L² primitive. -/
theorem conservative_operator (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) :
    ∃ V : realL2Space →L[ℝ] Trajectory T, ∀ f, RealTrajectory T (V f) ∧
      ∀ z, z = slopeMap T (shiftedKSHeightSlope φ hφ s T) f.val z ↔ z = V f := by
  let u := shiftedKSHeightSlope φ hφ s T
  have H := physical_conservative_L2 φ hφ s T
  let Z := fun f : realL2Space => (H f.val f.property).choose
  have spec (f : realL2Space) := (H f.val f.property).choose_spec
  let A := (linearTrajectoryCLM 0 T).restrictScalars ℝ
  let D := (linearizedSlopeDuhamel T u).restrictScalars ℝ
  have eqn (f : realL2Space) : Z f = A f.val - D (Z f) := (spec f).2.1
  let L : realL2Space →ₗ[ℝ] Trajectory T := {
    toFun := Z
    map_add' := by
      intro f g
      apply Eq.symm
      apply (spec (f+g)).2.2
      change Z f+Z g = A (f.val+g.val)-D (Z f+Z g)
      rw [map_add,map_add]
      exact (congrArg₂ (· + ·) (eqn f) (eqn g)).trans (by abel)
    map_smul' := by
      intro c f
      apply Eq.symm
      apply (spec (c • f)).2.2
      change c • Z f = A (c • f.val)-D (c • Z f)
      rw [map_smul,map_smul,← smul_sub,← eqn] }
  have closed : IsClosed (realL2Space : Set L2) :=
    isClosed_eq (conjugationL2.continuous.congr conjugationL2_apply) continuous_id
  let : CompleteSpace realL2Space := closed.completeSpace_coe
  have he : (L.graph : Set (realL2Space × Trajectory T)) =
      {p | p.2 = A p.1.val - D p.2} := by
    ext p
    change p.2 = Z p.1 ↔ p.2 = A p.1.val - D p.2
    exact ⟨fun h => h ▸ eqn p.1,fun h => (spec p.1).2.2 _ h⟩
  have hclosed : IsClosed (L.graph : Set (realL2Space × Trajectory T)) := by
    rw [he]
    exact isClosed_eq continuous_snd
      ((A.continuous.comp (continuous_subtype_val.comp continuous_fst)).sub (D.continuous.comp continuous_snd))
  refine ⟨ContinuousLinearMap.ofIsClosedGraph hclosed,?_⟩
  intro f
  exact ⟨(spec f).1,fun z => ⟨(spec f).2.2 z,fun h => h ▸ (spec f).2.1⟩⟩

end KS.Stability
