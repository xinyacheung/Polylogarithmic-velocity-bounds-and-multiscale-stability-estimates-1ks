module

public import KS.Semigroup.LinearTimeTesting
public import KS.MildSolutions.MildForcing
public import KS.Foundations.TriangleIntegral
public import KS.Regularity.MildHigherRegularity
import Mathlib.Tactic.Abel

/-! # The actual integral PDE in L² for the same mild solution on a fixed positive tail -/

@[expose] public section
noncomputable section
open MeasureTheory SchwartzMap LineDeriv
open scoped NNReal

namespace KS

theorem schwartzTestL2_evolutionForcingIntegral_sub (η : ℝ) (φ : Schwartz)
    (F : C(ℝ, L2)) (b t : ℝ) (hbt : b ≤ t) :
    schwartzTestL2 φ (evolutionForcingIntegral η F b t) -
      (∫ s : ℝ in b..t, schwartzTestL2 φ (F s)) =
      ∫ r : ℝ in b..t, schwartzTestL2 (schwartzLinear η φ) (evolutionForcingIntegral η F b r) := by
  let ψ := schwartzLinear η φ
  let K : C(ℝ × ℝ, ℂ) :=
    ⟨fun p => schwartzTestL2 ψ (evolutionForcingIntegrand η F p.1 p.2),
      (schwartzTestL2 ψ).continuous.comp (continuous_evolutionForcingIntegrand η F)⟩
  have hS := intervalIntegrable_evolutionForcingIntegrand η F b t t
  have htestS : IntervalIntegrable (fun s => schwartzTestL2 φ (evolutionForcingIntegrand η F t s))
      volume b t := ⟨(schwartzTestL2 φ).integrable_comp hS.1, (schwartzTestL2 φ).integrable_comp hS.2⟩
  have htestF : IntervalIntegrable (fun s => schwartzTestL2 φ (F s)) volume b t :=
    ((schwartzTestL2 φ).continuous.comp F.continuous).intervalIntegrable b t
  calc
    schwartzTestL2 φ (evolutionForcingIntegral η F b t) -
        (∫ s : ℝ in b..t, schwartzTestL2 φ (F s)) =
      (∫ s : ℝ in b..t, schwartzTestL2 φ (evolutionForcingIntegrand η F t s)) -
        (∫ s : ℝ in b..t, schwartzTestL2 φ (F s)) :=
      congrArg (fun z : ℂ => z - (∫ s : ℝ in b..t, schwartzTestL2 φ (F s)))
        ((schwartzTestL2 φ).intervalIntegral_comp_comm hS).symm
    _ = ∫ s : ℝ in b..t, schwartzTestL2 φ (evolutionForcingIntegrand η F t s) -
        schwartzTestL2 φ (F s) := (intervalIntegral.integral_sub htestS htestF).symm
    _ = ∫ s : ℝ in b..t, ∫ r : ℝ in s..t, K (r, s) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hbt
      intro s hs
      exact schwartzTestL2_evolution_lag_sub η φ (F s) s t hs.2.le
    _ = ∫ r : ℝ in b..t, ∫ s : ℝ in b..r, K (r, s) := (intervalIntegral_timeTriangle_swap K b t hbt).symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro r _
      exact (schwartzTestL2 ψ).intervalIntegral_comp_comm
        (intervalIntegrable_evolutionForcingIntegrand η F b r r)

def mildPDERHS (η : ℝ) (b T : ℝ≥0) (hb : 0 < b) (hbT : b ≤ T) (f : L2) (u : Trajectory T) :
    C(Set.Icc (b : ℝ) (T : ℝ), L2) :=
  let U := mildH2TrajectoryFrom η b T hb f u
  let uTail := u.comp (includeTimeIntervalFrom b T)
  let D4 := mildD4Trajectory η b T hb hbT f u
  let F := mildForcing η b T hb f u
  ⟨fun s => (-η) • uTail s - h2D2 (U s) - D4 s - F s,
    (((uTail.continuous.const_smul (-η)).sub (h2D2.continuous.comp U.continuous)).sub
      D4.continuous).sub F.continuous⟩

theorem mildPDERHS_apply (η : ℝ) (b T : ℝ≥0) (hb : 0 < b) (hbT : b ≤ T)
    (f : L2) (u : Trajectory T) (s : Set.Icc (b : ℝ) (T : ℝ)) :
    mildPDERHS η b T hb hbT f u s = (-η) • u (includeTimeIntervalFrom b T s) -
      h2D2 (mildH2TrajectoryFrom η b T hb f u s) - mildD4Trajectory η b T hb hbT f u s -
      mildForcing η b T hb f u s :=
  rfl

def mildPDERHSExtend (η : ℝ) (b T : ℝ≥0) (hb : 0 < b) (hbT : b ≤ T)
    (f : L2) (u : Trajectory T) : C(ℝ, L2) :=
  h2TailInputExtend hbT (mildPDERHS η b T hb hbT f u)

theorem mildPDERHSExtend_of_mem (η : ℝ) (b T : ℝ≥0) (hb : 0 < b) (hbT : b ≤ T)
    (f : L2) (u : Trajectory T) (s : ℝ) (hs : s ∈ Set.Icc (b : ℝ) (T : ℝ)) :
    mildPDERHSExtend η b T hb hbT f u s = mildPDERHS η b T hb hbT f u ⟨s, hs⟩ :=
  h2TailInputExtend_of_mem hbT _ s hs

theorem intervalIntegrable_mildPDERHSExtend (η : ℝ) (b T : ℝ≥0) (hb : 0 < b) (hbT : b ≤ T)
    (f : L2) (u : Trajectory T) (t : ℝ) :
    IntervalIntegrable (mildPDERHSExtend η b T hb hbT f u : ℝ → L2) volume (b : ℝ) t :=
  (mildPDERHSExtend η b T hb hbT f u).continuous.intervalIntegrable (b : ℝ) t

theorem mildPDERHS_overlap (η : ℝ) (b₁ b₂ T : ℝ≥0) (h₁ : 0 < b₁) (h₂ : 0 < b₂)
    (h₁T : b₁ ≤ T) (h₂T : b₂ ≤ T) (f : L2) (u : Trajectory T) (hu : IsWeightedMildSolution η T f u)
    (s₁ : Set.Icc (b₁ : ℝ) (T : ℝ)) (s₂ : Set.Icc (b₂ : ℝ) (T : ℝ))
    (hs : (s₁ : ℝ) = (s₂ : ℝ)) :
    mildPDERHS η b₁ T h₁ h₁T f u s₁ = mildPDERHS η b₂ T h₂ h₂T f u s₂ := by
  have htime : includeTimeIntervalFrom b₁ T s₁ = includeTimeIntervalFrom b₂ T s₂ := Subtype.ext hs
  rw [mildPDERHS_apply, mildPDERHS_apply, htime,
    mildH2TrajectoryFrom_overlap η b₁ b₂ T h₁ h₂ f u hu s₁ s₂ hs,
    mildD4Trajectory_overlap η b₁ b₂ T h₁ h₂ h₁T h₂T f u hu s₁ s₂ hs,
    mildForcing_overlap η b₁ b₂ T h₁ h₂ f u hu s₁ s₂ hs]

theorem schwartzTestL2_mildPDERHS (η : ℝ) (b T : ℝ≥0) (hb : 0 < b) (hbT : b ≤ T)
    (f : L2) (u : Trajectory T) (hu : IsWeightedMildSolution η T f u)
    (φ : Schwartz) (s : Set.Icc (b : ℝ) (T : ℝ)) :
    schwartzTestL2 φ (mildPDERHS η b T hb hbT f u s) =
      schwartzTestL2 (schwartzLinear η φ) (u (includeTimeIntervalFrom b T s)) -
        schwartzTestL2 φ (mildForcing η b T hb f u s) := by
  have hspace := schwartzTestL2_schwartzLinear η φ (u (includeTimeIntervalFrom b T s))
    (h2D2 (mildH2TrajectoryFrom η b T hb f u s)) (mildD4Trajectory η b T hb hbT f u s)
    (by rw [h2D2_toDistribution, h2ToL2_mildH2TrajectoryFrom η b T hb f u hu])
    (mildD4Trajectory_toDistribution η b T hb hbT f u hu s)
  rw [mildPDERHS_apply, map_sub, ← hspace]

theorem schwartzTestL2_mild_restart_sub (η : ℝ) (b T : ℝ≥0) (hb : 0 < b) (hbT : b ≤ T)
    (f : L2) (u : Trajectory T) (hu : IsWeightedMildSolution η T f u)
    (φ : Schwartz) (t : Set.Icc (b : ℝ) (T : ℝ)) :
    schwartzTestL2 φ (u (includeTimeIntervalFrom b T t) -
      u (includeTimeIntervalFrom b T (h2TailStartTime hbT))) =
      ∫ r : ℝ in (b : ℝ)..(t : ℝ), schwartzTestL2 (schwartzLinear η φ) (trajectoryExtend T u r) -
        schwartzTestL2 φ (h2TailInputExtend hbT (mildForcing η b T hb f u) r) := by
  let F := h2TailInputExtend hbT (mildForcing η b T hb f u)
  let u₀ := u (includeTimeIntervalFrom b T (h2TailStartTime hbT))
  let J := evolutionForcingIntegral η F (b : ℝ)
  let ψ := schwartzLinear η φ
  have hrestart (s : Set.Icc (b : ℝ) (T : ℝ)) :
      u (includeTimeIntervalFrom b T s) = evolution η ((s : ℝ) - (b : ℝ)).toNNReal u₀ - J (s : ℝ) :=
    hu.restart_forcing η b T hb hbT f u s
  have hcontS : Continuous (fun r : ℝ => schwartzTestL2 ψ (evolution η (r - (b : ℝ)).toNNReal u₀)) :=
    (schwartzTestL2 ψ).continuous.comp ((continuous_evolution η u₀).comp
      (continuous_real_toNNReal.comp (continuous_id.sub continuous_const)))
  have hcontU := (schwartzTestL2 ψ).continuous.comp (continuous_trajectoryExtend T u)
  have hcontF := (schwartzTestL2 φ).continuous.comp F.continuous
  have hJ : (∫ r : ℝ in (b : ℝ)..(t : ℝ), schwartzTestL2 ψ (J r)) =
      (∫ r : ℝ in (b : ℝ)..(t : ℝ), schwartzTestL2 ψ (evolution η (r - (b : ℝ)).toNNReal u₀)) -
      (∫ r : ℝ in (b : ℝ)..(t : ℝ), schwartzTestL2 ψ (trajectoryExtend T u r)) := by
    calc
      (∫ r : ℝ in (b : ℝ)..(t : ℝ), schwartzTestL2 ψ (J r)) =
          ∫ r : ℝ in (b : ℝ)..(t : ℝ), schwartzTestL2 ψ (evolution η (r - (b : ℝ)).toNNReal u₀) -
            schwartzTestL2 ψ (trajectoryExtend T u r) := by
        apply intervalIntegral.integral_congr_Ioo_of_le t.property.1
        intro r hr
        have hrTail : r ∈ Set.Icc (b : ℝ) (T : ℝ) := ⟨hr.1.le, hr.2.le.trans t.property.2⟩
        have hrFull : r ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨b.property.trans hrTail.1, hrTail.2⟩
        have hU : trajectoryExtend T u r = u (includeTimeIntervalFrom b T ⟨r, hrTail⟩) :=
          trajectoryExtend_of_mem T u r hrFull
        dsimp only
        rw [hU, hrestart ⟨r, hrTail⟩, map_sub]
        abel
      _ = _ := intervalIntegral.integral_sub (hcontS.intervalIntegrable _ _) (hcontU.intervalIntegrable _ _)
  have hlinear := schwartzTestL2_evolution_lag_sub η φ u₀ (b : ℝ) (t : ℝ) t.property.1
  have hforced := schwartzTestL2_evolutionForcingIntegral_sub η φ F (b : ℝ) (t : ℝ) t.property.1
  have hJvalue := sub_eq_iff_eq_add.mp (hforced.trans hJ)
  calc
    schwartzTestL2 φ (u (includeTimeIntervalFrom b T t) - u₀) =
        schwartzTestL2 φ (evolution η ((t : ℝ) - (b : ℝ)).toNNReal u₀) -
          schwartzTestL2 φ u₀ - schwartzTestL2 φ (J (t : ℝ)) := by
      rw [hrestart t, map_sub, map_sub]
      abel
    _ = (∫ r : ℝ in (b : ℝ)..(t : ℝ), schwartzTestL2 ψ (trajectoryExtend T u r)) -
        (∫ r : ℝ in (b : ℝ)..(t : ℝ), schwartzTestL2 φ (F r)) := by
      rw [hlinear, hJvalue]
      abel
    _ = _ := (intervalIntegral.integral_sub (hcontU.intervalIntegrable _ _)
      (hcontF.intervalIntegrable _ _)).symm

/-- For a fixed positive left endpoint, every terminal time uses the same continuous RHS. -/
theorem IsWeightedMildSolution.integralPDE_on_tail (η : ℝ) (b T : ℝ≥0)
    (hb : 0 < b) (hbT : b ≤ T) (f : L2) (u : Trajectory T)
    (hu : IsWeightedMildSolution η T f u) :
    ∀ t : Set.Icc (b : ℝ) (T : ℝ),
      u (includeTimeIntervalFrom b T t) - u (includeTimeIntervalFrom b T (h2TailStartTime hbT)) =
        ∫ s : ℝ in (b : ℝ)..(t : ℝ), mildPDERHSExtend η b T hb hbT f u s := by
  intro t
  apply l2_eq_of_schwartzTestL2_eq
  intro φ
  rw [schwartzTestL2_mild_restart_sub η b T hb hbT f u hu φ t,
    ← (schwartzTestL2 φ).intervalIntegral_comp_comm
      (intervalIntegrable_mildPDERHSExtend η b T hb hbT f u (t : ℝ))]
  apply intervalIntegral.integral_congr_Ioo_of_le t.property.1
  intro s hs
  have hsTail : s ∈ Set.Icc (b : ℝ) (T : ℝ) := ⟨hs.1.le, hs.2.le.trans t.property.2⟩
  have hsFull : s ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨b.property.trans hsTail.1, hsTail.2⟩
  have hU : trajectoryExtend T u s = u (includeTimeIntervalFrom b T ⟨s, hsTail⟩) :=
    trajectoryExtend_of_mem T u s hsFull
  dsimp only
  rw [mildPDERHSExtend_of_mem η b T hb hbT f u s hsTail,
    h2TailInputExtend_of_mem hbT _ s hsTail, hU]
  exact (schwartzTestL2_mildPDERHS η b T hb hbT f u hu φ ⟨s, hsTail⟩).symm

end KS
