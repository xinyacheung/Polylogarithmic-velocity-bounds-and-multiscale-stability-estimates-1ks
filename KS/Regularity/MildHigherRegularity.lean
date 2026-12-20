module

public import KS.Regularity.H2TailRestart
public import KS.Energy.H2Cancellation

/-! # Continuous third and fourth spatial derivatives of the same mild solution -/

@[expose] public section
noncomputable section
open MeasureTheory SchwartzMap LineDeriv
open scoped NNReal InnerProductSpace

namespace KS

def includeH2TailInterval (a δ T : ℝ≥0) (haδ : a ≤ δ) :
    C(Set.Icc (δ : ℝ) (T : ℝ), Set.Icc (a : ℝ) (T : ℝ)) :=
  ⟨fun t => ⟨t.val, (show (a : ℝ) ≤ (δ : ℝ) from haδ).trans t.property.1, t.property.2⟩,
    continuous_subtype_val.subtype_mk _⟩

theorem h2TailElapsed_pos (a δ T : ℝ≥0) (haδ : a < δ) (t : Set.Icc (δ : ℝ) (T : ℝ)) :
    0 < h2TailElapsed (includeH2TailInterval a δ T haδ.le t) :=
  sub_pos.mpr ((show (a : ℝ) < (δ : ℝ) from haδ).trans_le t.property.1)

def shiftH2TailInterval (a δ T : ℝ≥0) :
    C(Set.Icc (δ : ℝ) (T : ℝ), Set.Icc ((δ : ℝ) - (a : ℝ)) ((T : ℝ) - (a : ℝ))) :=
  ⟨fun t => ⟨(t : ℝ) - (a : ℝ), sub_le_sub_right t.property.1 _, sub_le_sub_right t.property.2 _⟩,
    (continuous_subtype_val.sub continuous_const).subtype_mk _⟩

def linearH2TailLift (η : ℝ) (a δ T : ℝ≥0) (haδ : a < δ) (hδT : δ ≤ T) (f : L2) :
    C(Set.Icc (δ : ℝ) (T : ℝ), H2) :=
  let b : ℝ≥0 := ⟨(δ : ℝ) - (a : ℝ), sub_nonneg.mpr haδ.le⟩
  let L : ℝ≥0 := ⟨(T : ℝ) - (a : ℝ), sub_nonneg.mpr (haδ.le.trans hδT)⟩
  (linearH2TrajectoryFrom η b L (sub_pos.mpr haδ) f).comp (shiftH2TailInterval a δ T)

theorem linearH2TailLift_apply (η : ℝ) (a δ T : ℝ≥0) (haδ : a < δ) (hδT : δ ≤ T) (f : L2)
    (t : Set.Icc (δ : ℝ) (T : ℝ)) :
    linearH2TailLift η a δ T haδ hδT f t =
      evolutionL2ToH2 η (h2TailElapsed (includeH2TailInterval a δ T haδ.le t))
        (h2TailElapsed_pos a δ T haδ t) f := by
  let b : ℝ≥0 := ⟨(δ : ℝ) - (a : ℝ), sub_nonneg.mpr haδ.le⟩
  let L : ℝ≥0 := ⟨(T : ℝ) - (a : ℝ), sub_nonneg.mpr (haδ.le.trans hδT)⟩
  have hb : 0 < b := sub_pos.mpr haδ
  exact linearH2TrajectoryFrom_eq_evolutionL2ToH2 η b L hb f (shiftH2TailInterval a δ T t)

def mildD2H2TrajectoryFrom (η : ℝ) (a δ T : ℝ≥0) (ha : 0 < a) (haδ : a < δ) (hδT : δ ≤ T)
    (f : L2) (u : Trajectory T) : C(Set.Icc (δ : ℝ) (T : ℝ), H2) :=
  let haT : a ≤ T := haδ.le.trans hδT
  let U := mildH2TrajectoryFrom η a T ha f u
  linearH2TailLift η a δ T haδ hδT (h2D2 (U (h2TailStartTime haT))) -
    (h2TailIntegral η haT (h2TailSquareData h2D2 U)).comp (includeH2TailInterval a δ T haδ.le)

theorem mildD2H2TrajectoryFrom_apply (η : ℝ) (a δ T : ℝ≥0)
    (ha : 0 < a) (haδ : a < δ) (hδT : δ ≤ T) (f : L2) (u : Trajectory T)
    (t : Set.Icc (δ : ℝ) (T : ℝ)) :
    let haT := haδ.le.trans hδT
    let U := mildH2TrajectoryFrom η a T ha f u
    let tₐ := includeH2TailInterval a δ T haδ.le t
    mildD2H2TrajectoryFrom η a δ T ha haδ hδT f u t =
      evolutionL2ToH2 η (h2TailElapsed tₐ) (h2TailElapsed_pos a δ T haδ t)
        (h2D2 (U (h2TailStartTime haT))) -
      h2TailIntegral η haT (h2TailSquareData h2D2 U) tₐ := by
  simp only [mildD2H2TrajectoryFrom, ContinuousMap.sub_apply, ContinuousMap.comp_apply, linearH2TailLift_apply]

theorem h2ToL2_mildD2H2TrajectoryFrom (η : ℝ) (a δ T : ℝ≥0)
    (ha : 0 < a) (haδ : a < δ) (hδT : δ ≤ T) (f : L2) (u : Trajectory T)
    (hu : IsWeightedMildSolution η T f u) (t : Set.Icc (δ : ℝ) (T : ℝ)) :
    h2ToL2 (mildD2H2TrajectoryFrom η a δ T ha haδ hδT f u t) =
      h2D2 (mildH2TrajectoryFrom η δ T (ha.trans haδ) f u t) := by
  let haT : a ≤ T := haδ.le.trans hδT
  let tₐ := includeH2TailInterval a δ T haδ.le t
  rw [mildD2H2TrajectoryFrom_apply, map_sub, h2ToL2_evolutionL2ToH2]
  exact (h2D2_mildH2TrajectoryFrom_restart η a T ha haT f u hu tₐ).symm.trans
    (congrArg h2D2 (mildH2TrajectoryFrom_overlap η a δ T ha (ha.trans haδ) f u hu tₐ t rfl))

theorem h2ToL2_mildD2H2TrajectoryFrom_toDistribution (η : ℝ) (a δ T : ℝ≥0)
    (ha : 0 < a) (haδ : a < δ) (hδT : δ ≤ T) (f : L2) (u : Trajectory T)
    (hu : IsWeightedMildSolution η T f u) (t : Set.Icc (δ : ℝ) (T : ℝ)) :
    (h2ToL2 (mildD2H2TrajectoryFrom η a δ T ha haδ hδT f u t) : 𝓢'(ℝ, ℂ)) =
      ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (u (includeTimeIntervalFrom δ T t) : 𝓢'(ℝ, ℂ))) := by
  rw [h2ToL2_mildD2H2TrajectoryFrom η a δ T ha haδ hδT f u hu, h2D2_toDistribution,
    h2ToL2_mildH2TrajectoryFrom η δ T (ha.trans haδ) f u hu]

theorem mildD2H2TrajectoryFrom_overlap (η : ℝ) (a₁ a₂ δ₁ δ₂ T : ℝ≥0)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (h₁ : a₁ < δ₁) (h₂ : a₂ < δ₂) (h₁T : δ₁ ≤ T) (h₂T : δ₂ ≤ T)
    (f : L2) (u : Trajectory T) (hu : IsWeightedMildSolution η T f u)
    (t₁ : Set.Icc (δ₁ : ℝ) (T : ℝ)) (t₂ : Set.Icc (δ₂ : ℝ) (T : ℝ))
    (ht : (t₁ : ℝ) = (t₂ : ℝ)) :
    mildD2H2TrajectoryFrom η a₁ δ₁ T ha₁ h₁ h₁T f u t₁ =
      mildD2H2TrajectoryFrom η a₂ δ₂ T ha₂ h₂ h₂T f u t₂ := by
  apply h2ToL2_injective
  apply l2_toDistribution_injective
  have htime : includeTimeIntervalFrom δ₁ T t₁ = includeTimeIntervalFrom δ₂ T t₂ := Subtype.ext ht
  calc
    (h2ToL2 (mildD2H2TrajectoryFrom η a₁ δ₁ T ha₁ h₁ h₁T f u t₁) : 𝓢'(ℝ, ℂ)) =
        ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (u (includeTimeIntervalFrom δ₁ T t₁) : 𝓢'(ℝ, ℂ))) :=
      h2ToL2_mildD2H2TrajectoryFrom_toDistribution η a₁ δ₁ T ha₁ h₁ h₁T f u hu t₁
    _ = ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (u (includeTimeIntervalFrom δ₂ T t₂) : 𝓢'(ℝ, ℂ))) :=
      congrArg (fun s : TimeInterval T => ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (u s : 𝓢'(ℝ, ℂ)))) htime
    _ = _ := (h2ToL2_mildD2H2TrajectoryFrom_toDistribution η a₂ δ₂ T ha₂ h₂ h₂T f u hu t₂).symm

theorem intervalIntegrable_h2TailSquareD3Kernel (η : ℝ) {a T : ℝ≥0} (haT : a ≤ T)
    (U : C(Set.Icc (a : ℝ) (T : ℝ), H2)) (t : Set.Icc (a : ℝ) (T : ℝ)) :
    IntervalIntegrable (tailDerivativeIntegrand η (fun r => evolutionD3 η r.val r.property)
      haT (h2TailSquareData h2D2 U) (t : ℝ)) volume (a : ℝ) (t : ℝ) :=
  intervalIntegrable_tailDerivativeIntegrand η h2D2 _
    (fun r => h2D2_evolutionD1ToH2 η r.val r.property) haT (h2TailSquareData h2D2 U) t

theorem h2D2_mildD2H2TrajectoryFrom_eq_integral (η : ℝ) (a δ T : ℝ≥0)
    (ha : 0 < a) (haδ : a < δ) (hδT : δ ≤ T) (f : L2) (u : Trajectory T)
    (t : Set.Icc (δ : ℝ) (T : ℝ)) :
    let haT := haδ.le.trans hδT
    let U := mildH2TrajectoryFrom η a T ha f u
    let tₐ := includeH2TailInterval a δ T haδ.le t
    h2D2 (mildD2H2TrajectoryFrom η a δ T ha haδ hδT f u t) =
      evolutionD2 η (h2TailElapsed tₐ) (h2TailElapsed_pos a δ T haδ t)
        (h2D2 (U (h2TailStartTime haT))) -
      ∫ s : ℝ in (a : ℝ)..(t : ℝ), tailDerivativeIntegrand η
        (fun r => evolutionD3 η r.val r.property) haT (h2TailSquareData h2D2 U) (t : ℝ) s := by
  simp only [mildD2H2TrajectoryFrom_apply, map_sub, h2D2_evolutionL2ToH2, h2D2_h2TailIntegral]
  rfl

/-- Use an earlier starting time for the lift on the whole closed positive-time interval. -/
def mildD2H2Trajectory (η : ℝ) (δ T : ℝ≥0) (hδ : 0 < δ) (hδT : δ ≤ T)
    (f : L2) (u : Trajectory T) : C(Set.Icc (δ : ℝ) (T : ℝ), H2) :=
  mildD2H2TrajectoryFrom η (δ / 2) δ T (half_pos hδ) (half_lt_self hδ) hδT f u

theorem h2ToL2_mildD2H2Trajectory (η : ℝ) (δ T : ℝ≥0)
    (hδ : 0 < δ) (hδT : δ ≤ T) (f : L2) (u : Trajectory T)
    (hu : IsWeightedMildSolution η T f u) (t : Set.Icc (δ : ℝ) (T : ℝ)) :
    h2ToL2 (mildD2H2Trajectory η δ T hδ hδT f u t) = h2D2 (mildH2TrajectoryFrom η δ T hδ f u t) :=
  h2ToL2_mildD2H2TrajectoryFrom η (δ / 2) δ T (half_pos hδ) (half_lt_self hδ) hδT f u hu t

def mildD3Trajectory (η : ℝ) (δ T : ℝ≥0) (hδ : 0 < δ) (hδT : δ ≤ T)
    (f : L2) (u : Trajectory T) : C(Set.Icc (δ : ℝ) (T : ℝ), L2) :=
  let V := mildD2H2Trajectory η δ T hδ hδT f u
  ⟨fun t => h2D1 (V t), h2D1.continuous.comp V.continuous⟩

def mildD4Trajectory (η : ℝ) (δ T : ℝ≥0) (hδ : 0 < δ) (hδT : δ ≤ T)
    (f : L2) (u : Trajectory T) : C(Set.Icc (δ : ℝ) (T : ℝ), L2) :=
  let V := mildD2H2Trajectory η δ T hδ hδT f u
  ⟨fun t => h2D2 (V t), h2D2.continuous.comp V.continuous⟩

theorem mildD3Trajectory_toDistribution (η : ℝ) (δ T : ℝ≥0)
    (hδ : 0 < δ) (hδT : δ ≤ T) (f : L2) (u : Trajectory T)
    (hu : IsWeightedMildSolution η T f u) (t : Set.Icc (δ : ℝ) (T : ℝ)) :
    (mildD3Trajectory η δ T hδ hδT f u t : 𝓢'(ℝ, ℂ)) =
      ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (u (includeTimeIntervalFrom δ T t) : 𝓢'(ℝ, ℂ)))) := by
  change (h2D1 (mildD2H2Trajectory η δ T hδ hδT f u t) : 𝓢'(ℝ, ℂ)) = _
  rw [h2D1_toDistribution, h2ToL2_mildD2H2Trajectory η δ T hδ hδT f u hu, h2D2_toDistribution,
    h2ToL2_mildH2TrajectoryFrom η δ T hδ f u hu]

theorem mildD4Trajectory_toDistribution (η : ℝ) (δ T : ℝ≥0)
    (hδ : 0 < δ) (hδT : δ ≤ T) (f : L2) (u : Trajectory T)
    (hu : IsWeightedMildSolution η T f u) (t : Set.Icc (δ : ℝ) (T : ℝ)) :
    (mildD4Trajectory η δ T hδ hδT f u t : 𝓢'(ℝ, ℂ)) =
      ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (∂_{(1 : ℝ)}
        (u (includeTimeIntervalFrom δ T t) : 𝓢'(ℝ, ℂ))))) := by
  change (h2D2 (mildD2H2Trajectory η δ T hδ hδT f u t) : 𝓢'(ℝ, ℂ)) = _
  rw [h2D2_toDistribution, h2ToL2_mildD2H2Trajectory η δ T hδ hδT f u hu, h2D2_toDistribution,
    h2ToL2_mildH2TrajectoryFrom η δ T hδ f u hu]

theorem mildD3Trajectory_overlap (η : ℝ) (δ₁ δ₂ T : ℝ≥0)
    (h₁ : 0 < δ₁) (h₂ : 0 < δ₂) (h₁T : δ₁ ≤ T) (h₂T : δ₂ ≤ T)
    (f : L2) (u : Trajectory T) (hu : IsWeightedMildSolution η T f u)
    (t₁ : Set.Icc (δ₁ : ℝ) (T : ℝ)) (t₂ : Set.Icc (δ₂ : ℝ) (T : ℝ))
    (ht : (t₁ : ℝ) = (t₂ : ℝ)) :
    mildD3Trajectory η δ₁ T h₁ h₁T f u t₁ = mildD3Trajectory η δ₂ T h₂ h₂T f u t₂ :=
  congrArg h2D1 (mildD2H2TrajectoryFrom_overlap η (δ₁ / 2) (δ₂ / 2) δ₁ δ₂ T
    (half_pos h₁) (half_pos h₂) (half_lt_self h₁) (half_lt_self h₂) h₁T h₂T f u hu t₁ t₂ ht)

theorem mildD4Trajectory_overlap (η : ℝ) (δ₁ δ₂ T : ℝ≥0)
    (h₁ : 0 < δ₁) (h₂ : 0 < δ₂) (h₁T : δ₁ ≤ T) (h₂T : δ₂ ≤ T)
    (f : L2) (u : Trajectory T) (hu : IsWeightedMildSolution η T f u)
    (t₁ : Set.Icc (δ₁ : ℝ) (T : ℝ)) (t₂ : Set.Icc (δ₂ : ℝ) (T : ℝ))
    (ht : (t₁ : ℝ) = (t₂ : ℝ)) :
    mildD4Trajectory η δ₁ T h₁ h₁T f u t₁ = mildD4Trajectory η δ₂ T h₂ h₂T f u t₂ :=
  congrArg h2D2 (mildD2H2TrajectoryFrom_overlap η (δ₁ / 2) (δ₂ / 2) δ₁ δ₂ T
    (half_pos h₁) (half_pos h₂) (half_lt_self h₁) (half_lt_self h₂) h₁T h₂T f u hu t₁ t₂ ht)

theorem star_h2ToL2_mildH2TrajectoryFrom (η : ℝ) (δ T : ℝ≥0) (hδ : 0 < δ)
    (f : L2) (u : Trajectory T) (hu : IsWeightedMildSolution η T f u) (hreal : RealTrajectory T u)
    (t : Set.Icc (δ : ℝ) (T : ℝ)) :
    star (h2ToL2 (mildH2TrajectoryFrom η δ T hδ f u t)) = h2ToL2 (mildH2TrajectoryFrom η δ T hδ f u t) := by
  rw [h2ToL2_mildH2TrajectoryFrom η δ T hδ f u hu]
  exact hreal _

theorem star_h2ToL2_localSolutionH2TrajectoryFrom (η : ℝ) (δ R₀ : ℝ≥0) (hδ : 0 < δ)
    (f : InitialBall R₀) (hreal : star f.val = f.val) (t : Set.Icc (δ : ℝ) (localTime η R₀ : ℝ)) :
    let U := mildH2TrajectoryFrom η δ (localTime η R₀) hδ f.val (localSolution η R₀ f)
    star (h2ToL2 (U t)) = h2ToL2 (U t) :=
  star_h2ToL2_mildH2TrajectoryFrom η δ (localTime η R₀) hδ f.val (localSolution η R₀ f)
    (localSolution_isWeightedMildSolution η R₀ f) (real_localSolution η R₀ f hreal) t

theorem re_inner_mildH2TrajectoryFrom_square_eq_zero (η : ℝ) (δ T : ℝ≥0) (hδ : 0 < δ)
    (f : L2) (u : Trajectory T) (hu : IsWeightedMildSolution η T f u) (hreal : RealTrajectory T u)
    (t : Set.Icc (δ : ℝ) (T : ℝ)) :
    let U := mildH2TrajectoryFrom η δ T hδ f u
    (⟪u (includeTimeIntervalFrom δ T t), h2TailSquareData h2D1 U t⟫_ℂ).re = 0 := by
  dsimp only
  rw [← h2ToL2_mildH2TrajectoryFrom η δ T hδ f u hu, h2TailSquareData_apply]
  exact re_inner_h2ToL2_h2D1_square_eq_zero _
    (star_h2ToL2_mildH2TrajectoryFrom η δ T hδ f u hu hreal t)

end KS
