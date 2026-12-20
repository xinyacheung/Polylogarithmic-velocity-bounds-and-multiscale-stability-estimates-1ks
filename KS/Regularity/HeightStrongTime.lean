module

public import KS.Regularity.HeightStrongIntegral
public import KS.Regularity.MildTimeDerivative
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Positive-time derivatives of the original height in L² and H¹ -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped NNReal Topology

namespace KS

/-- Clamping of the given H¹ height, with both physical projections unchanged. -/
def heightH1TimeExtend (T : ℝ≥0) (Φ : C(TimeInterval T, H1)) : C(ℝ, H1) :=
  ⟨fun r => Φ (Set.projIcc 0 (T : ℝ) T.property r),
    Φ.continuous.comp continuous_projIcc⟩

theorem heightH1TimeExtend_apply (T : ℝ≥0) (Φ : C(TimeInterval T, H1)) (r : ℝ) :
    heightH1TimeExtend T Φ r = Φ (Set.projIcc 0 (T : ℝ) T.property r) :=
  rfl

theorem h1ToL2_heightH1TimeExtend (T : ℝ≥0) (Φ : C(TimeInterval T, H1)) (r : ℝ) :
    h1ToL2 (heightH1TimeExtend T Φ r) = trajectoryExtend T (heightValueTrajectory T Φ) r :=
  rfl

theorem h1D1_heightH1TimeExtend (T : ℝ≥0) (Φ : C(TimeInterval T, H1)) (r : ℝ) :
    h1D1 (heightH1TimeExtend T Φ r) = trajectoryExtend T (heightSlopeTrajectory T Φ) r :=
  rfl

theorem h1GraphLift_heightH1TimeExtend (T : ℝ≥0) (Φ : C(TimeInterval T, H1)) (r : ℝ) :
    h1GraphLift (trajectoryExtend T (heightValueTrajectory T Φ) r,
      trajectoryExtend T (heightSlopeTrajectory T Φ) r) = heightH1TimeExtend T Φ r :=
  h1GraphLift_h1ToL2_h1D1 (heightH1TimeExtend T Φ r)

theorem hasDerivAt_heightValueTrajectoryExtend_on_tail (b T : ℝ≥0) (hb : 0 < b) (hbT : b ≤ T)
    (φ₀ : H1) (Φ : C(TimeInterval T, H1)) (hWP : IsHeightSchwartzIntegralSolution T φ₀ Φ)
    (r : ℝ) (hr : r ∈ Set.Ioo (b : ℝ) (T : ℝ)) :
    HasDerivAt (trajectoryExtend T (heightValueTrajectory T Φ))
      (heightStrongRHSExtend b T hb hbT φ₀ Φ r) r := by
  let R := heightStrongRHSExtend b T hb hbT φ₀ Φ
  let a := heightValueTrajectory T Φ
  let a₀ := a (includeTimeIntervalFrom b T (h2TailStartTime hbT))
  have hFTC := intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_heightStrongRHSExtend b T hb hbT φ₀ Φ (b : ℝ) r)
    (R.continuous.stronglyMeasurableAtFilter volume (𝓝 r)) R.continuous.continuousAt
  apply (hFTC.const_add a₀).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
  have htTail : t ∈ Set.Icc (b : ℝ) (T : ℝ) := ⟨ht.1.le, ht.2.le⟩
  have htFull : t ∈ Set.Icc 0 (T : ℝ) := ⟨b.property.trans htTail.1, htTail.2⟩
  rw [trajectoryExtend_of_mem T a t htFull]
  exact (sub_eq_iff_eq_add.mp
    (heightValueTrajectory_integralPDE_on_tail b T hb hbT φ₀ Φ hWP ⟨t, htTail⟩)).trans
      (add_comm _ _)

theorem hasDerivAt_heightValueTrajectoryExtend_on_tail_apply (b T : ℝ≥0) (hb : 0 < b) (hbT : b ≤ T)
    (φ₀ : H1) (Φ : C(TimeInterval T, H1)) (hWP : IsHeightSchwartzIntegralSolution T φ₀ Φ)
    (r : ℝ) (hr : r ∈ Set.Ioo (b : ℝ) (T : ℝ)) :
    HasDerivAt (trajectoryExtend T (heightValueTrajectory T Φ))
      (heightStrongRHS b T hb hbT φ₀ Φ ⟨r, hr.1.le, hr.2.le⟩) r := by
  rw [← heightStrongRHSExtend_of_mem b T hb hbT φ₀ Φ r ⟨hr.1.le, hr.2.le⟩]
  exact hasDerivAt_heightValueTrajectoryExtend_on_tail b T hb hbT φ₀ Φ hWP r hr

theorem hasDerivAt_heightValueTrajectoryExtend (T : ℝ≥0) (φ₀ : H1) (Φ : C(TimeInterval T, H1))
    (hWP : IsHeightSchwartzIntegralSolution T φ₀ Φ)
    (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) (T : ℝ)) :
    ∃ (b : ℝ≥0) (hb : 0 < b) (hbT : b ≤ T), (b : ℝ) < r ∧
      HasDerivAt (trajectoryExtend T (heightValueTrajectory T Φ))
        (heightStrongRHSExtend b T hb hbT φ₀ Φ r) r := by
  let b : ℝ≥0 := ⟨r / 2, (half_pos hr.1).le⟩
  have hb : 0 < b := half_pos hr.1
  have hbr : (b : ℝ) < r := half_lt_self hr.1
  have hbT : b ≤ T := (hbr.trans hr.2).le
  exact ⟨b, hb, hbT, hbr,
    hasDerivAt_heightValueTrajectoryExtend_on_tail b T hb hbT φ₀ Φ hWP r ⟨hbr, hr.2⟩⟩

theorem differentiableOn_heightValueTrajectoryExtend (T : ℝ≥0) (φ₀ : H1)
    (Φ : C(TimeInterval T, H1)) (hWP : IsHeightSchwartzIntegralSolution T φ₀ Φ) :
    DifferentiableOn ℝ (trajectoryExtend T (heightValueTrajectory T Φ))
      (Set.Ioo (0 : ℝ) (T : ℝ)) := by
  intro r hr
  obtain ⟨_, _, _, _, hderiv⟩ := hasDerivAt_heightValueTrajectoryExtend T φ₀ Φ hWP r hr
  exact hderiv.differentiableAt.differentiableWithinAt

theorem continuousOn_deriv_heightValueTrajectoryExtend (T : ℝ≥0) (φ₀ : H1)
    (Φ : C(TimeInterval T, H1)) (hWP : IsHeightSchwartzIntegralSolution T φ₀ Φ) :
    ContinuousOn (deriv (trajectoryExtend T (heightValueTrajectory T Φ)))
      (Set.Ioo (0 : ℝ) (T : ℝ)) := by
  intro r hr
  obtain ⟨b, hb, hbT, hbr, _⟩ := hasDerivAt_heightValueTrajectoryExtend T φ₀ Φ hWP r hr
  let R := heightStrongRHSExtend b T hb hbT φ₀ Φ
  have hlocal : deriv (trajectoryExtend T (heightValueTrajectory T Φ)) =ᶠ[𝓝 r] R := by
    filter_upwards [Ioo_mem_nhds hbr hr.2] with t ht
    exact (hasDerivAt_heightValueTrajectoryExtend_on_tail b T hb hbT φ₀ Φ hWP t ht).deriv
  exact (R.continuous.continuousAt.congr_of_eventuallyEq hlocal).continuousWithinAt

theorem contDiffOn_heightValueTrajectoryExtend (T : ℝ≥0) (φ₀ : H1)
    (Φ : C(TimeInterval T, H1)) (hWP : IsHeightSchwartzIntegralSolution T φ₀ Φ) :
    ContDiffOn ℝ 1 (trajectoryExtend T (heightValueTrajectory T Φ)) (Set.Ioo (0 : ℝ) (T : ℝ)) := by
  have hopen : IsOpen (Set.Ioo (0 : ℝ) (T : ℝ)) := isOpen_Ioo
  refine (contDiffOn_one_iff_derivWithin hopen.uniqueDiffOn).mpr
    ⟨differentiableOn_heightValueTrajectoryExtend T φ₀ Φ hWP, ?_⟩
  exact (continuousOn_deriv_heightValueTrajectoryExtend T φ₀ Φ hWP).congr fun r hr =>
    derivWithin_of_isOpen hopen hr

/-- The graph lift of the L² height and slope right-hand sides. Its two physical
projections agree with those right-hand sides at interior points of a solution. -/
def heightStrongH1RHS (b T : ℝ≥0) (hb : 0 < b) (hbT : b ≤ T)
    (φ₀ : H1) (Φ : C(TimeInterval T, H1)) : C(Set.Icc (b : ℝ) (T : ℝ), H1) :=
  let R := heightStrongRHS b T hb hbT φ₀ Φ
  let S := mildPDERHS 0 b T hb hbT (h1D1 φ₀) (heightSlopeTrajectory T Φ)
  ⟨fun s => h1GraphLift (R s, S s), h1GraphLift.continuous.comp (R.continuous.prodMk S.continuous)⟩

theorem heightStrongH1RHS_apply (b T : ℝ≥0) (hb : 0 < b) (hbT : b ≤ T)
    (φ₀ : H1) (Φ : C(TimeInterval T, H1)) (s : Set.Icc (b : ℝ) (T : ℝ)) :
    heightStrongH1RHS b T hb hbT φ₀ Φ s =
      h1GraphLift (heightStrongRHS b T hb hbT φ₀ Φ s,
        mildPDERHS 0 b T hb hbT (h1D1 φ₀) (heightSlopeTrajectory T Φ) s) :=
  rfl

theorem hasDerivAt_heightH1TimeExtend_on_tail (b T : ℝ≥0) (hb : 0 < b) (hbT : b ≤ T)
    (φ₀ : H1) (Φ : C(TimeInterval T, H1)) (hWP : IsHeightSchwartzIntegralSolution T φ₀ Φ)
    (r : ℝ) (hr : r ∈ Set.Ioo (b : ℝ) (T : ℝ)) :
    HasDerivAt (heightH1TimeExtend T Φ : ℝ → H1)
      (heightStrongH1RHS b T hb hbT φ₀ Φ ⟨r, hr.1.le, hr.2.le⟩) r := by
  let u := heightSlopeTrajectory T Φ
  have ha := hasDerivAt_heightValueTrajectoryExtend_on_tail_apply b T hb hbT φ₀ Φ hWP r hr
  have hu := heightSlope_mild_of_schwartzIntegral T φ₀ Φ hWP
  have hs := hu.hasDerivAt_trajectoryExtend_on_tail_apply 0 b T hb hbT (h1D1 φ₀) u r hr
  have hpair := ha.prodMk hs
  have hlift := (h1GraphLift.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r hpair
  apply hlift.congr_of_eventuallyEq
  exact Eventually.of_forall fun t => (h1GraphLift_heightH1TimeExtend T Φ t).symm

theorem heightStrongH1RHS_physical_projections (b T : ℝ≥0) (hb : 0 < b) (hbT : b ≤ T)
    (φ₀ : H1) (Φ : C(TimeInterval T, H1)) (hWP : IsHeightSchwartzIntegralSolution T φ₀ Φ)
    (r : ℝ) (hr : r ∈ Set.Ioo (b : ℝ) (T : ℝ)) :
    let s : Set.Icc (b : ℝ) (T : ℝ) := ⟨r, hr.1.le, hr.2.le⟩
    let Q := heightStrongH1RHS b T hb hbT φ₀ Φ s
    h1ToL2 Q = heightStrongRHS b T hb hbT φ₀ Φ s ∧
      h1D1 Q = mildPDERHS 0 b T hb hbT (h1D1 φ₀) (heightSlopeTrajectory T Φ) s := by
  let s : Set.Icc (b : ℝ) (T : ℝ) := ⟨r, hr.1.le, hr.2.le⟩
  let Q := heightStrongH1RHS b T hb hbT φ₀ Φ s
  let u := heightSlopeTrajectory T Φ
  have hQ := hasDerivAt_heightH1TimeExtend_on_tail b T hb hbT φ₀ Φ hWP r hr
  have ha := hasDerivAt_heightValueTrajectoryExtend_on_tail_apply b T hb hbT φ₀ Φ hWP r hr
  have hu := heightSlope_mild_of_schwartzIntegral T φ₀ Φ hWP
  have hs := hu.hasDerivAt_trajectoryExtend_on_tail_apply 0 b T hb hbT (h1D1 φ₀) u r hr
  have hqa : HasDerivAt (trajectoryExtend T (heightValueTrajectory T Φ)) (h1ToL2 Q) r :=
    (h1ToL2.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r hQ
  have hqs : HasDerivAt (trajectoryExtend T u) (h1D1 Q) r :=
    (h1D1.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r hQ
  exact ⟨hqa.unique ha, hqs.unique hs⟩

theorem differentiableOn_heightH1TimeExtend (T : ℝ≥0) (φ₀ : H1)
    (Φ : C(TimeInterval T, H1)) (hWP : IsHeightSchwartzIntegralSolution T φ₀ Φ) :
    DifferentiableOn ℝ (heightH1TimeExtend T Φ : ℝ → H1) (Set.Ioo (0 : ℝ) (T : ℝ)) := by
  intro r hr
  obtain ⟨b, hb, hbT, hbr, _⟩ := hasDerivAt_heightValueTrajectoryExtend T φ₀ Φ hWP r hr
  exact (hasDerivAt_heightH1TimeExtend_on_tail b T hb hbT φ₀ Φ hWP r ⟨hbr, hr.2⟩)
    |>.differentiableAt.differentiableWithinAt

theorem continuousOn_deriv_heightH1TimeExtend (T : ℝ≥0) (φ₀ : H1)
    (Φ : C(TimeInterval T, H1)) (hWP : IsHeightSchwartzIntegralSolution T φ₀ Φ) :
    ContinuousOn (deriv (heightH1TimeExtend T Φ : ℝ → H1)) (Set.Ioo (0 : ℝ) (T : ℝ)) := by
  intro r hr
  obtain ⟨b, hb, hbT, hbr, _⟩ := hasDerivAt_heightValueTrajectoryExtend T φ₀ Φ hWP r hr
  let Q := heightStrongH1RHS b T hb hbT φ₀ Φ
  have hlocal : deriv (heightH1TimeExtend T Φ : ℝ → H1) =ᶠ[𝓝 r]
      Q ∘ Set.projIcc (b : ℝ) (T : ℝ) hbT := by
    filter_upwards [Ioo_mem_nhds hbr hr.2] with t ht
    have htTail : t ∈ Set.Icc (b : ℝ) (T : ℝ) := ⟨ht.1.le, ht.2.le⟩
    rw [Function.comp_apply, Set.projIcc_of_mem (a := (b : ℝ)) (b := (T : ℝ)) hbT htTail]
    exact (hasDerivAt_heightH1TimeExtend_on_tail b T hb hbT φ₀ Φ hWP t ht).deriv
  exact ((Q.continuous.comp continuous_projIcc).continuousAt.congr_of_eventuallyEq hlocal)
    |>.continuousWithinAt

theorem contDiffOn_heightH1TimeExtend (T : ℝ≥0) (φ₀ : H1)
    (Φ : C(TimeInterval T, H1)) (hWP : IsHeightSchwartzIntegralSolution T φ₀ Φ) :
    ContDiffOn ℝ 1 (heightH1TimeExtend T Φ : ℝ → H1) (Set.Ioo (0 : ℝ) (T : ℝ)) := by
  have hopen : IsOpen (Set.Ioo (0 : ℝ) (T : ℝ)) := isOpen_Ioo
  refine (contDiffOn_one_iff_derivWithin hopen.uniqueDiffOn).mpr
    ⟨differentiableOn_heightH1TimeExtend T φ₀ Φ hWP, ?_⟩
  exact (continuousOn_deriv_heightH1TimeExtend T φ₀ Φ hWP).congr fun r hr =>
    derivWithin_of_isOpen hopen hr

end KS
