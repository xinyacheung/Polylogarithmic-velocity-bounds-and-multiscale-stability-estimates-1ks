module

public import KS.MildSolutions.FiniteMildExistence
public import KS.Foundations.TimeWeight

/-! # One continuous half-line trajectory with the original mild equation on every prefix -/

@[expose] public section
noncomputable section
open Filter
open scoped NNReal Topology

namespace KS

def globalRestriction (T : ℝ≥0) (G : C(ℝ≥0, L2)) : Trajectory T :=
  ⟨fun t => G (timeNNReal t), G.continuous.comp (continuous_timeNNReal T)⟩

theorem globalRestriction_apply (T : ℝ≥0) (G : C(ℝ≥0, L2)) (t : TimeInterval T) :
    globalRestriction T G t = G (timeNNReal t) := rfl

theorem globalRestriction_terminalTime (T : ℝ≥0) (G : C(ℝ≥0, L2)) :
    globalRestriction T G (terminalTime T) = G T := rfl

theorem globalMildSolution_unique (η : ℝ) (f : L2) (G H : C(ℝ≥0, L2))
    (hG : ∀ T : ℝ≥0, IsWeightedMildSolution η T f (globalRestriction T G))
    (hH : ∀ T : ℝ≥0, IsWeightedMildSolution η T f (globalRestriction T H)) : G = H := by
  apply ContinuousMap.ext
  intro t
  have h := weightedMildSolution_unique η t f _ _ (hG t) (hH t)
  simpa only [globalRestriction_terminalTime] using congrArg (fun u : Trajectory t => u (terminalTime t)) h

theorem existsUnique_globalMildSolution (f : L2) (hf : star f = f) :
    ∃! G : C(ℝ≥0, L2), ∀ T : ℝ≥0, IsWeightedMildSolution 0 T f (globalRestriction T G) := by
  let U (T : ℝ≥0) : Trajectory T := Classical.choose (exists_finiteRealMildSolution T f hf)
  have hU (T : ℝ≥0) : IsWeightedMildSolution 0 T f (U T) :=
    (Classical.choose_spec (exists_finiteRealMildSolution T f hf)).1
  let value (t : ℝ≥0) := U t (terminalTime t)
  have hvalue (t S : ℝ≥0) (ht : t ≤ S) :
      value t = U S ⟨(t : ℝ), t.property, ht⟩ := by
    have h := weightedMildSolution_prefix_unique 0 (le_refl t) ht f (U t) (U S) (hU t) (hU S)
    exact congrArg (fun u : Trajectory t => u (terminalTime t)) h
  have hcontinuous : Continuous value := continuous_iff_continuousAt.mpr fun t => by
    let S := t + 1
    have htS : t < S := lt_add_of_pos_right t zero_lt_one
    have hfixed : Continuous (fun s : ℝ≥0 => trajectoryExtend S (U S) (s : ℝ)) :=
      (continuous_trajectoryExtend S (U S)).comp continuous_subtype_val
    have hlocal : value =ᶠ[𝓝 t] fun s : ℝ≥0 => trajectoryExtend S (U S) (s : ℝ) := by
      filter_upwards [eventually_lt_nhds htS] with s hs
      exact (hvalue s S hs.le).trans (trajectoryExtend_of_mem S (U S) (s : ℝ) ⟨s.property, hs.le⟩).symm
    exact hfixed.continuousAt.congr_of_eventuallyEq hlocal
  let G : C(ℝ≥0, L2) := ⟨value, hcontinuous⟩
  have hrestriction (T : ℝ≥0) : globalRestriction T G = U T := by
    apply ContinuousMap.ext
    intro t
    exact hvalue (timeNNReal t) T t.property.2
  have hG (T : ℝ≥0) : IsWeightedMildSolution 0 T f (globalRestriction T G) := by
    rw [hrestriction]
    exact hU T
  exact ⟨G, hG, fun H hH => globalMildSolution_unique 0 f H G hH hG⟩

def globalSolution (f : L2) (hf : star f = f) : C(ℝ≥0, L2) :=
  Classical.choose (existsUnique_globalMildSolution f hf).exists

theorem globalSolution_isWeightedMildSolution (f : L2) (hf : star f = f) (T : ℝ≥0) :
    IsWeightedMildSolution 0 T f (globalRestriction T (globalSolution f hf)) :=
  Classical.choose_spec (existsUnique_globalMildSolution f hf).exists T

theorem globalRestriction_globalSolution_eq (f : L2) (hf : star f = f) (T : ℝ≥0)
    (u : Trajectory T) (hu : IsWeightedMildSolution 0 T f u) :
    globalRestriction T (globalSolution f hf) = u :=
  weightedMildSolution_unique 0 T f _ u (globalSolution_isWeightedMildSolution f hf T) hu

theorem real_globalRestriction_globalSolution (f : L2) (hf : star f = f) (T : ℝ≥0) :
    RealTrajectory T (globalRestriction T (globalSolution f hf)) := by
  obtain ⟨u, hu, hreal⟩ := exists_finiteRealMildSolution T f hf
  rw [globalRestriction_globalSolution_eq f hf T u hu]
  exact hreal

theorem real_globalSolution (f : L2) (hf : star f = f) (t : ℝ≥0) :
    star (globalSolution f hf t) = globalSolution f hf t :=
  real_globalRestriction_globalSolution f hf t (terminalTime t)

theorem globalSolution_initial (f : L2) (hf : star f = f) : globalSolution f hf 0 = f :=
  (globalSolution_isWeightedMildSolution f hf 0).initial 0 0 f _

def weightedGlobalSolution (η : ℝ) (f : L2) (hf : star f = f) : C(ℝ≥0, L2) :=
  ⟨fun t => Real.exp (-η * (t : ℝ)) • globalSolution f hf t,
    (continuous_const.mul continuous_subtype_val).rexp.smul (globalSolution f hf).continuous⟩

theorem globalRestriction_weightedGlobalSolution (η : ℝ) (f : L2) (hf : star f = f) (T : ℝ≥0) :
    globalRestriction T (weightedGlobalSolution η f hf) =
      timeWeight η T (globalRestriction T (globalSolution f hf)) :=
  ContinuousMap.ext fun t => (timeWeight_apply η T (globalRestriction T (globalSolution f hf)) t).symm

theorem weightedGlobalSolution_isWeightedMildSolution (η : ℝ) (f : L2) (hf : star f = f) (T : ℝ≥0) :
    IsWeightedMildSolution η T f (globalRestriction T (weightedGlobalSolution η f hf)) := by
  rw [globalRestriction_weightedGlobalSolution]
  exact (isWeightedMildSolution_timeWeight_iff η T f _).mpr (globalSolution_isWeightedMildSolution f hf T)

theorem globalRestriction_weightedGlobalSolution_eq (η : ℝ) (f : L2) (hf : star f = f) (T : ℝ≥0)
    (u : Trajectory T) (hu : IsWeightedMildSolution η T f u) :
    globalRestriction T (weightedGlobalSolution η f hf) = u :=
  weightedMildSolution_unique η T f _ u (weightedGlobalSolution_isWeightedMildSolution η f hf T) hu

theorem real_globalRestriction_weightedGlobalSolution (η : ℝ) (f : L2) (hf : star f = f) (T : ℝ≥0) :
    RealTrajectory T (globalRestriction T (weightedGlobalSolution η f hf)) := by
  rw [globalRestriction_weightedGlobalSolution]
  exact real_timeWeight η T _ (real_globalRestriction_globalSolution f hf T)

theorem real_weightedGlobalSolution (η : ℝ) (f : L2) (hf : star f = f) (t : ℝ≥0) :
    star (weightedGlobalSolution η f hf t) = weightedGlobalSolution η f hf t :=
  real_globalRestriction_weightedGlobalSolution η f hf t (terminalTime t)

theorem weightedGlobalSolution_initial (η : ℝ) (f : L2) (hf : star f = f) :
    weightedGlobalSolution η f hf 0 = f := by
  change globalRestriction 0 (weightedGlobalSolution η f hf) (initialTime 0) = f
  rw [globalRestriction_weightedGlobalSolution, timeWeight_initial]
  exact globalSolution_initial f hf

theorem existsUnique_weightedGlobalMildSolution (η : ℝ) (f : L2) (hf : star f = f) :
    ∃! G : C(ℝ≥0, L2), ∀ T : ℝ≥0, IsWeightedMildSolution η T f (globalRestriction T G) :=
  ⟨weightedGlobalSolution η f hf, weightedGlobalSolution_isWeightedMildSolution η f hf,
    fun G hG => globalMildSolution_unique η f G _ hG (weightedGlobalSolution_isWeightedMildSolution η f hf)⟩

theorem norm_globalSolution_le_exp (f : L2) (hf : star f = f) (t : ℝ≥0) :
    ‖globalSolution f hf t‖ ≤ Real.exp ((1 / 4 : ℝ) * (t : ℝ)) * ‖f‖ := by
  have htime : (terminalTime t : ℝ) = (t : ℝ) := rfl
  simpa only [globalRestriction_terminalTime, sub_zero, htime] using
    (globalSolution_isWeightedMildSolution f hf t).norm_le_exp 0 t f _
      (real_globalRestriction_globalSolution f hf t) (terminalTime t)

theorem norm_weightedGlobalSolution_le_exp (η : ℝ) (f : L2) (hf : star f = f) (t : ℝ≥0) :
    ‖weightedGlobalSolution η f hf t‖ ≤ Real.exp ((1 / 4 - η) * (t : ℝ)) * ‖f‖ := by
  have htime : (terminalTime t : ℝ) = (t : ℝ) := rfl
  simpa only [globalRestriction_terminalTime, htime] using
    (weightedGlobalSolution_isWeightedMildSolution η f hf t).norm_le_exp η t f _
      (real_globalRestriction_weightedGlobalSolution η f hf t) (terminalTime t)

end KS
