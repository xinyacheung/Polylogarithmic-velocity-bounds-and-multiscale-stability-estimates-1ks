module

public import KS.Regularity.H2TailIntegral
public import KS.Regularity.DerivativeCompatibility
public import KS.MildSolutions.IntegralRestart

/-! # Identification of the H² tail restart with the original mild solution -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal

namespace KS

def h2TailStartTime {a T : ℝ≥0} (haT : a ≤ T) : Set.Icc (a : ℝ) (T : ℝ) :=
  ⟨(a : ℝ), le_rfl, haT⟩

def h2TailElapsed {a T : ℝ≥0} (t : Set.Icc (a : ℝ) (T : ℝ)) : ℝ≥0 :=
  ⟨(t : ℝ) - (a : ℝ), (h2TailLength_mem t).1⟩

/-- The original function and both weak derivatives of the square use these fixed projections. -/
def h2TailSquareData {a T : ℝ≥0} (P : H2 →L[ℂ] L2)
    (U : C(Set.Icc (a : ℝ) (T : ℝ), H2)) : C(Set.Icc (a : ℝ) (T : ℝ), L2) :=
  ⟨fun s => P (h2Mul (U s) (U s)), P.continuous.comp (continuous_h2Square.comp U.continuous)⟩

theorem h2TailSquareData_apply {a T : ℝ≥0} (P : H2 →L[ℂ] L2)
    (U : C(Set.Icc (a : ℝ) (T : ℝ), H2)) (s : Set.Icc (a : ℝ) (T : ℝ)) :
    h2TailSquareData P U s = P (h2Mul (U s) (U s)) :=
  rfl

def h2TailRestart (η : ℝ) {a T : ℝ≥0} (haT : a ≤ T)
    (U : C(Set.Icc (a : ℝ) (T : ℝ), H2)) : C(Set.Icc (a : ℝ) (T : ℝ), H2) :=
  ⟨fun t => evolutionH2 η (h2TailElapsed t) (U (h2TailStartTime haT)),
    (continuous_evolutionH2 η (U (h2TailStartTime haT))).comp
      ((continuous_subtype_val.sub continuous_const).subtype_mk _)⟩ -
    h2TailIntegral η haT (h2TailSquareData h2ToL2 U)

theorem h2TailRestart_apply (η : ℝ) {a T : ℝ≥0} (haT : a ≤ T)
    (U : C(Set.Icc (a : ℝ) (T : ℝ), H2)) (t : Set.Icc (a : ℝ) (T : ℝ)) :
    h2TailRestart η haT U t = evolutionH2 η (h2TailElapsed t) (U (h2TailStartTime haT)) -
      h2TailIntegral η haT (h2TailSquareData h2ToL2 U) t :=
  rfl

theorem h2ToL2_h2TailSquareIntegral_eq_original (η : ℝ) (a T : ℝ≥0) (ha : 0 < a) (haT : a ≤ T)
    (f : L2) (u : Trajectory T) (hu : IsWeightedMildSolution η T f u)
    (t : Set.Icc (a : ℝ) (T : ℝ)) :
    h2ToL2 (h2TailIntegral η haT (h2TailSquareData h2ToL2 (mildH2TrajectoryFrom η a T ha f u)) t) =
      ∫ s : ℝ in (a : ℝ)..(t : ℝ), duhamelOriginalIntegrand η T u u (includeTimeIntervalFrom a T t) s := by
  rw [h2ToL2_h2TailIntegral]
  apply intervalIntegral.integral_congr_Ioo_of_le t.property.1
  intro s hs
  have hsTail : s ∈ Set.Icc (a : ℝ) (T : ℝ) := ⟨hs.1.le, hs.2.le.trans t.property.2⟩
  have hsFull : s ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨a.property.trans hsTail.1, hsTail.2⟩
  let lag := positiveTimeOfReal ⟨(t : ℝ) - s, sub_pos.mpr hs.2⟩
  rw [tailDerivativeIntegrand_of_mem η _ haT _ (t : ℝ) s hsTail hs.2,
    duhamelOriginalIntegrand_of_mem η T u u (includeTimeIntervalFrom a T t) s hsFull hs.2]
  exact congrArg (fun y : L2 => Real.exp (η * s) • y)
    ((endpoint1_productL1_mildH2TrajectoryFrom η a T ha f u hu ⟨s, hsTail⟩ lag.val lag.property).1).symm

theorem h2ToL2_h2TailRestart (η : ℝ) (a T : ℝ≥0) (ha : 0 < a) (haT : a ≤ T)
    (f : L2) (u : Trajectory T) (hu : IsWeightedMildSolution η T f u)
    (t : Set.Icc (a : ℝ) (T : ℝ)) :
    h2ToL2 (h2TailRestart η haT (mildH2TrajectoryFrom η a T ha f u) t) =
      u (includeTimeIntervalFrom a T t) := by
  rw [h2TailRestart_apply, map_sub, h2ToL2_evolutionH2,
    h2ToL2_mildH2TrajectoryFrom η a T ha f u hu,
    h2ToL2_h2TailSquareIntegral_eq_original η a T ha haT f u hu]
  exact (hu.restart η T f u (includeTimeIntervalFrom a T (h2TailStartTime haT))
    (includeTimeIntervalFrom a T t) t.property.1).symm

theorem h2TailRestart_eq_mildH2TrajectoryFrom (η : ℝ) (a T : ℝ≥0) (ha : 0 < a) (haT : a ≤ T)
    (f : L2) (u : Trajectory T) (hu : IsWeightedMildSolution η T f u) :
    h2TailRestart η haT (mildH2TrajectoryFrom η a T ha f u) = mildH2TrajectoryFrom η a T ha f u :=
  ContinuousMap.ext fun t => h2ToL2_injective
    ((h2ToL2_h2TailRestart η a T ha haT f u hu t).trans
      (h2ToL2_mildH2TrajectoryFrom η a T ha f u hu t).symm)

theorem h2D2_h2TailIntegral_square (η : ℝ) {a T : ℝ≥0} (haT : a ≤ T)
    (U : C(Set.Icc (a : ℝ) (T : ℝ), H2)) (t : Set.Icc (a : ℝ) (T : ℝ)) :
    h2D2 (h2TailIntegral η haT (h2TailSquareData h2ToL2 U) t) =
      h2ToL2 (h2TailIntegral η haT (h2TailSquareData h2D2 U) t) := by
  rw [h2D2_h2TailIntegral, h2ToL2_h2TailIntegral]
  apply intervalIntegral.integral_congr_Ioo_of_le t.property.1
  intro s hs
  have hsTail : s ∈ Set.Icc (a : ℝ) (T : ℝ) := ⟨hs.1.le, hs.2.le.trans t.property.2⟩
  let lag := positiveTimeOfReal ⟨(t : ℝ) - s, sub_pos.mpr hs.2⟩
  rw [tailDerivativeIntegrand_of_mem η (fun r => evolutionD3 η r.val r.property) haT _ _ s hsTail hs.2,
    tailDerivativeIntegrand_of_mem η (fun r => evolutionD1 η r.val r.property) haT _ _ s hsTail hs.2]
  exact congrArg (fun y : L2 => Real.exp (η * s) • y)
    (evolutionD3_h2ToL2 η lag.val lag.property (h2Mul (U ⟨s, hsTail⟩) (U ⟨s, hsTail⟩)))

theorem h2D2_mildH2TrajectoryFrom_restart (η : ℝ) (a T : ℝ≥0) (ha : 0 < a) (haT : a ≤ T)
    (f : L2) (u : Trajectory T) (hu : IsWeightedMildSolution η T f u)
    (t : Set.Icc (a : ℝ) (T : ℝ)) :
    let U := mildH2TrajectoryFrom η a T ha f u
    h2D2 (U t) = evolution η (h2TailElapsed t) (h2D2 (U (h2TailStartTime haT))) -
      h2ToL2 (h2TailIntegral η haT (h2TailSquareData h2D2 U) t) := by
  have h := congrArg (fun U : C(Set.Icc (a : ℝ) (T : ℝ), H2) => h2D2 (U t))
    (h2TailRestart_eq_mildH2TrajectoryFrom η a T ha haT f u hu)
  simpa only [h2TailRestart_apply, map_sub, h2D2_evolutionH2, h2D2_h2TailIntegral_square] using h.symm

theorem h2D2_mildH2TrajectoryFrom_restart_integral (η : ℝ) (a T : ℝ≥0) (ha : 0 < a) (haT : a ≤ T)
    (f : L2) (u : Trajectory T) (hu : IsWeightedMildSolution η T f u)
    (t : Set.Icc (a : ℝ) (T : ℝ)) :
    let U := mildH2TrajectoryFrom η a T ha f u
    h2D2 (U t) = evolution η (h2TailElapsed t) (h2D2 (U (h2TailStartTime haT))) -
      ∫ s : ℝ in (a : ℝ)..(t : ℝ), tailDerivativeIntegrand η
        (fun r => evolutionD1 η r.val r.property) haT (h2TailSquareData h2D2 U) (t : ℝ) s := by
  simpa only [h2ToL2_h2TailIntegral] using h2D2_mildH2TrajectoryFrom_restart η a T ha haT f u hu t

end KS
