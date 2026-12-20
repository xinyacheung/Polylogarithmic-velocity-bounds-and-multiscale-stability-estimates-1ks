module

public import KS.Regularity.H2TailRestart
public import KS.Semigroup.L2DerivativeContinuity

/-! # The forcing representation of the same mild solution on a positive time tail -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal

namespace KS

def mildForcing (η : ℝ) (b T : ℝ≥0) (hb : 0 < b) (f : L2) (u : Trajectory T) :
    C(Set.Icc (b : ℝ) (T : ℝ), L2) :=
  let P₁ := h2TailSquareData h2D1 (mildH2TrajectoryFrom η b T hb f u)
  ⟨fun s => Real.exp (η * (s : ℝ)) • P₁ s,
    ((continuous_const.mul continuous_subtype_val).rexp).smul P₁.continuous⟩

theorem mildForcing_apply (η : ℝ) (b T : ℝ≥0) (hb : 0 < b) (f : L2) (u : Trajectory T)
    (s : Set.Icc (b : ℝ) (T : ℝ)) :
    mildForcing η b T hb f u s =
      Real.exp (η * (s : ℝ)) • h2TailSquareData h2D1 (mildH2TrajectoryFrom η b T hb f u) s :=
  rfl

theorem mildForcing_overlap (η : ℝ) (b₁ b₂ T : ℝ≥0) (h₁ : 0 < b₁) (h₂ : 0 < b₂)
    (f : L2) (u : Trajectory T) (hu : IsWeightedMildSolution η T f u)
    (s₁ : Set.Icc (b₁ : ℝ) (T : ℝ)) (s₂ : Set.Icc (b₂ : ℝ) (T : ℝ))
    (hs : (s₁ : ℝ) = (s₂ : ℝ)) :
    mildForcing η b₁ T h₁ f u s₁ = mildForcing η b₂ T h₂ f u s₂ := by
  rw [mildForcing_apply, mildForcing_apply, hs, h2TailSquareData_apply,
    h2TailSquareData_apply, mildH2TrajectoryFrom_overlap η b₁ b₂ T h₁ h₂ f u hu s₁ s₂ hs]

/-- The clamped lag also defines a continuous kernel on the whole time plane. -/
def evolutionForcingIntegrand (η : ℝ) (F : C(ℝ, L2)) (t s : ℝ) : L2 :=
  evolution η (t - s).toNNReal (F s)

set_option maxHeartbeats 600000 in
theorem continuous_evolutionForcingIntegrand (η : ℝ) (F : C(ℝ, L2)) :
    Continuous (Function.uncurry (evolutionForcingIntegrand η F)) := by
  have hlag : Continuous (fun p : ℝ × ℝ => (p.1 - p.2).toNNReal) :=
    continuous_real_toNNReal.comp (continuous_fst.sub continuous_snd)
  have hargs : Continuous (fun p : ℝ × ℝ => ((p.1 - p.2).toNNReal, F p.2)) :=
    hlag.prodMk (F.continuous.comp continuous_snd)
  have hkernel := (continuous_evolution_joint η).comp hargs
  change Continuous (fun p : ℝ × ℝ => evolution η (p.1 - p.2).toNNReal (F p.2))
  exact hkernel

theorem intervalIntegrable_evolutionForcingIntegrand (η : ℝ) (F : C(ℝ, L2)) (a b t : ℝ) :
    IntervalIntegrable (evolutionForcingIntegrand η F t) volume a b :=
  ((continuous_evolutionForcingIntegrand η F).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _

def evolutionForcingIntegral (η : ℝ) (F : C(ℝ, L2)) (b t : ℝ) : L2 :=
  ∫ s : ℝ in b..t, evolutionForcingIntegrand η F t s

theorem evolutionForcingIntegral_mildForcing_eq_original (η : ℝ) (b T : ℝ≥0)
    (hb : 0 < b) (hbT : b ≤ T) (f : L2) (u : Trajectory T)
    (hu : IsWeightedMildSolution η T f u) (t : Set.Icc (b : ℝ) (T : ℝ)) :
    evolutionForcingIntegral η (h2TailInputExtend hbT (mildForcing η b T hb f u)) (b : ℝ) (t : ℝ) =
      ∫ s : ℝ in (b : ℝ)..(t : ℝ), duhamelOriginalIntegrand η T u u (includeTimeIntervalFrom b T t) s := by
  apply intervalIntegral.integral_congr_Ioo_of_le t.property.1
  intro s hs
  have hsTail : s ∈ Set.Icc (b : ℝ) (T : ℝ) := ⟨hs.1.le, hs.2.le.trans t.property.2⟩
  have hsFull : s ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨b.property.trans hsTail.1, hsTail.2⟩
  let lag := positiveTimeOfReal ⟨(t : ℝ) - s, sub_pos.mpr hs.2⟩
  have hlag : ((t : ℝ) - s).toNNReal = lag.val :=
    Real.toNNReal_of_nonneg (sub_nonneg.mpr hs.2.le)
  rw [evolutionForcingIntegrand, h2TailInputExtend_of_mem hbT _ s hsTail, mildForcing_apply,
    hlag, ContinuousLinearMap.map_smul_of_tower,
    duhamelOriginalIntegrand_of_mem η T u u (includeTimeIntervalFrom b T t) s hsFull hs.2]
  exact congrArg (fun y : L2 => Real.exp (η * s) • y)
    ((endpoint1_productL1_mildH2TrajectoryFrom η b T hb f u hu ⟨s, hsTail⟩ lag.val lag.property).2).symm

theorem IsWeightedMildSolution.restart_forcing (η : ℝ) (b T : ℝ≥0)
    (hb : 0 < b) (hbT : b ≤ T) (f : L2) (u : Trajectory T)
    (hu : IsWeightedMildSolution η T f u) (t : Set.Icc (b : ℝ) (T : ℝ)) :
    u (includeTimeIntervalFrom b T t) = evolution η ((t : ℝ) - (b : ℝ)).toNNReal
        (u (includeTimeIntervalFrom b T (h2TailStartTime hbT))) -
      evolutionForcingIntegral η (h2TailInputExtend hbT (mildForcing η b T hb f u)) (b : ℝ) (t : ℝ) := by
  have hlag : ((t : ℝ) - (b : ℝ)).toNNReal =
      elapsedTime (includeTimeIntervalFrom b T (h2TailStartTime hbT))
        (includeTimeIntervalFrom b T t) t.property.1 :=
    Real.toNNReal_of_nonneg (sub_nonneg.mpr t.property.1)
  rw [evolutionForcingIntegral_mildForcing_eq_original η b T hb hbT f u hu, hlag]
  exact hu.restart η T f u (includeTimeIntervalFrom b T (h2TailStartTime hbT))
    (includeTimeIntervalFrom b T t) t.property.1

end KS
