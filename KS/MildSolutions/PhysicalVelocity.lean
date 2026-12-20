import KS.MildSolutions.GlobalMildSolution
import KS.Foundations.TimeWeight

/-! # The mild equation for the physical velocity -/

open MeasureTheory
open scoped NNReal
noncomputable section
namespace KS

/-- The velocity equation on every closed time interval. The nonlinear
term is the spatial derivative of U²/2, with a minus sign in the mild formula. -/
def IsPhysicalVelocityMildSolution (U₀ : L2) (U : C(ℝ≥0, L2)) : Prop :=
  ∀ (T : ℝ≥0) (t : TimeInterval T),
    U (timeNNReal t) = evolution 0 (timeNNReal t) U₀ -
      (1 / 2 : ℂ) • duhamelTrajectory 0 T (globalRestriction T U) (globalRestriction T U) t

/-- Recover the physical velocity by solving for the half-velocity first. -/
def physicalVelocity (U₀ : L2) (hu : star U₀ = U₀) : C(ℝ≥0, L2) :=
  (2 : ℝ) • globalSolution ((1 / 2 : ℝ) • U₀) (by rw [star_real_smul_L2,hu])

theorem physicalVelocity_initial (U₀ : L2) (hu : star U₀ = U₀) :
    physicalVelocity U₀ hu 0 = U₀ := by
  change (2 : ℝ) • globalSolution ((1 / 2 : ℝ) • U₀) _ 0 = U₀
  rw [globalSolution_initial,smul_smul]
  norm_num

private theorem physical_mild_scaled_iff (f : L2) (G : C(ℝ≥0, L2)) :
    IsPhysicalVelocityMildSolution ((2 : ℂ) • f) ((2 : ℂ) • G) ↔
      ∀ T : ℝ≥0, IsWeightedMildSolution 0 T f (globalRestriction T G) := by
  have restriction (T : ℝ≥0) :
      globalRestriction T ((2 : ℂ) • G) = (2 : ℂ) • globalRestriction T G := rfl
  have point (T : ℝ≥0) (t : TimeInterval T) :
      ((2 : ℂ) • G) (timeNNReal t) = evolution 0 (timeNNReal t) ((2 : ℂ) • f) -
        (1 / 2 : ℂ) • duhamelTrajectory 0 T (globalRestriction T ((2 : ℂ) • G))
          (globalRestriction T ((2 : ℂ) • G)) t ↔
        G (timeNNReal t) = evolution 0 (timeNNReal t) f -
          ∫ s : ℝ in 0..(t : ℝ), duhamelOriginalIntegrand 0 T
            (globalRestriction T G) (globalRestriction T G) t s := by
    rw [restriction, map_smul, duhamelTrajectory_smul_left, duhamelTrajectory_smul_right]
    simp only [ContinuousMap.smul_apply, smul_smul]
    norm_num
    rw [← smul_sub]
    rw [show duhamelTrajectory 0 T (globalRestriction T G) (globalRestriction T G) t =
          ∫ s : ℝ in 0..(t : ℝ), duhamelOriginalIntegrand 0 T
            (globalRestriction T G) (globalRestriction T G) t s from
      duhamelValue_eq_originalIntegral 0 T _ _ t]
    constructor
    · intro he
      have H := congrArg (fun u : L2 => (1 / 2 : ℂ) • u) he
      simpa only [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num,one_smul] using H
    · exact congrArg (fun u : L2 => (2 : ℂ) • u)
  exact ⟨fun h T t => (point T t).mp (h T t), fun h T t => (point T t).mpr (h T t)⟩

theorem physicalVelocity_unique_mild (U₀ : L2) (hu : star U₀ = U₀) :
    IsPhysicalVelocityMildSolution U₀ (physicalVelocity U₀ hu) ∧
      ∀ U : C(ℝ≥0, L2), IsPhysicalVelocityMildSolution U₀ U → U = physicalVelocity U₀ hu := by
  let f : L2 := (1 / 2 : ℝ) • U₀
  have hf : star f = f := by dsimp only [f]; rw [star_real_smul_L2,hu]
  let G := globalSolution f hf
  have f2 : (2 : ℂ) • f = U₀ := by
    change (2 : ℝ) • ((1 / 2 : ℝ) • U₀) = U₀
    rw [smul_smul]
    norm_num
  have phys : physicalVelocity U₀ hu = (2 : ℂ) • G := by
    apply ContinuousMap.ext
    intro t
    rfl
  refine ⟨?_,?_⟩
  · rw [phys,← f2]
    exact (physical_mild_scaled_iff f G).mpr (globalSolution_isWeightedMildSolution f hf)
  · intro U hm
    let V : C(ℝ≥0, L2) := (1 / 2 : ℂ) • U
    have V2 : (2 : ℂ) • V = U := by
      dsimp only [V]
      rw [smul_smul]
      norm_num
    have mild : ∀ T : ℝ≥0, IsWeightedMildSolution 0 T f (globalRestriction T V) := by
      apply (physical_mild_scaled_iff f V).mp
      rwa [f2,V2]
    have eq := globalMildSolution_unique 0 f V G mild (globalSolution_isWeightedMildSolution f hf)
    rw [phys,← V2,eq]

end KS
