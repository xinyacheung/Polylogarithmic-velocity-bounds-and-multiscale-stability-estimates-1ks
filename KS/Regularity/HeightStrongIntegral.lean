module

public import KS.MildSolutions.HeightWeakTime
public import KS.Foundations.H2Product
public import KS.Regularity.MildHigherRegularity
import Mathlib.Tactic.Abel

/-! # Bochner integration of the original height equation on a positive-time tail -/

@[expose] public section
noncomputable section
open MeasureTheory Filter SchwartzMap LineDeriv
open scoped NNReal Topology

namespace KS

/-- The physical height equation's continuous L² right-hand side on a closed tail. -/
def heightStrongRHS (b T : ℝ≥0) (hb : 0 < b) (hbT : b ≤ T)
    (φ₀ : H1) (Φ : C(TimeInterval T, H1)) : C(Set.Icc (b : ℝ) (T : ℝ), L2) :=
  let u := heightSlopeTrajectory T Φ
  let U := mildH2TrajectoryFrom 0 b T hb (h1D1 φ₀) u
  let V := mildD2H2Trajectory 0 b T hb hbT (h1D1 φ₀) u
  ⟨fun s => -h2ToL2 (h2Mul (U s) (U s)) - h2D1 (U s) - h2D1 (V s),
    ((h2ToL2.continuous.comp (continuous_h2Square.comp U.continuous)).neg.sub
      (h2D1.continuous.comp U.continuous)).sub (h2D1.continuous.comp V.continuous)⟩

theorem heightStrongRHS_apply (b T : ℝ≥0) (hb : 0 < b) (hbT : b ≤ T)
    (φ₀ : H1) (Φ : C(TimeInterval T, H1)) (s : Set.Icc (b : ℝ) (T : ℝ)) :
    let u := heightSlopeTrajectory T Φ
    let U := mildH2TrajectoryFrom 0 b T hb (h1D1 φ₀) u
    let V := mildD2H2Trajectory 0 b T hb hbT (h1D1 φ₀) u
    heightStrongRHS b T hb hbT φ₀ Φ s =
      -h2ToL2 (h2Mul (U s) (U s)) - h2D1 (U s) - h2D1 (V s) := rfl

theorem heightStrongRHS_apply_eq_mildD3 (b T : ℝ≥0) (hb : 0 < b) (hbT : b ≤ T)
    (φ₀ : H1) (Φ : C(TimeInterval T, H1)) (s : Set.Icc (b : ℝ) (T : ℝ)) :
    let u := heightSlopeTrajectory T Φ
    let U := mildH2TrajectoryFrom 0 b T hb (h1D1 φ₀) u
    heightStrongRHS b T hb hbT φ₀ Φ s =
      -h2ToL2 (h2Mul (U s) (U s)) - h2D1 (U s) -
        mildD3Trajectory 0 b T hb hbT (h1D1 φ₀) u s := rfl

/-- The positive-time lift of the original slope gives the second and fourth spatial
derivatives of the original height as actual L² functions. -/
theorem heightStrong_tail_spatialGraphs (b T : ℝ≥0) (hb : 0 < b) (hbT : b ≤ T)
    (φ₀ : H1) (Φ : C(TimeInterval T, H1)) (hWP : IsHeightSchwartzIntegralSolution T φ₀ Φ)
    (s : Set.Icc (b : ℝ) (T : ℝ)) :
    let u := heightSlopeTrajectory T Φ
    let U := mildH2TrajectoryFrom 0 b T hb (h1D1 φ₀) u
    let V := mildD2H2Trajectory 0 b T hb hbT (h1D1 φ₀) u
    let t := includeTimeIntervalFrom b T s
    let A := (heightValueTrajectory T Φ t : 𝓢'(ℝ, ℂ))
    h2ToL2 (U s) = u t ∧
      (h2D1 (U s) : 𝓢'(ℝ, ℂ)) = ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} A) ∧
      (h2D1 (V s) : 𝓢'(ℝ, ℂ)) = ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} A))) := by
  let u := heightSlopeTrajectory T Φ
  let t := includeTimeIntervalFrom b T s
  have hu := heightSlope_mild_of_schwartzIntegral T φ₀ Φ hWP
  have hU := h2ToL2_mildH2TrajectoryFrom 0 b T hb (h1D1 φ₀) u hu s
  have hD : (u t : 𝓢'(ℝ, ℂ)) = ∂_{(1 : ℝ)} (heightValueTrajectory T Φ t : 𝓢'(ℝ, ℂ)) :=
    h1D1_toDistribution (Φ t)
  refine ⟨hU, ?_, ?_⟩
  · change (h2D1 (mildH2TrajectoryFrom 0 b T hb (h1D1 φ₀) u s) : 𝓢'(ℝ, ℂ)) =
      ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (heightValueTrajectory T Φ t : 𝓢'(ℝ, ℂ)))
    rw [h2D1_toDistribution, hU, hD]
  · change (mildD3Trajectory 0 b T hb hbT (h1D1 φ₀) u s : 𝓢'(ℝ, ℂ)) =
      ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (∂_{(1 : ℝ)}
        (heightValueTrajectory T Φ t : 𝓢'(ℝ, ℂ)))))
    rw [mildD3Trajectory_toDistribution 0 b T hb hbT (h1D1 φ₀) u hu s, hD]

theorem coeFn_heightStrongTailSquare_eq_productL1 (b T : ℝ≥0) (hb : 0 < b) (hbT : b ≤ T)
    (φ₀ : H1) (Φ : C(TimeInterval T, H1)) (hWP : IsHeightSchwartzIntegralSolution T φ₀ Φ)
    (s : Set.Icc (b : ℝ) (T : ℝ)) :
    let u := heightSlopeTrajectory T Φ
    let U := mildH2TrajectoryFrom 0 b T hb (h1D1 φ₀) u
    let t := includeTimeIntervalFrom b T s
    (h2ToL2 (h2Mul (U s) (U s)) : ℝ → ℂ) =ᵐ[volume] productL1 (u t) (u t) := by
  let U := mildH2TrajectoryFrom 0 b T hb (h1D1 φ₀) (heightSlopeTrajectory T Φ)
  have hU := (heightStrong_tail_spatialGraphs b T hb hbT φ₀ Φ hWP s).1
  simpa only [U, hU] using coeFn_h2ToL2_h2Mul_eq_productL1 (U s) (U s)

theorem schwartzTestL2_heightStrongRHS (b T : ℝ≥0) (hb : 0 < b) (hbT : b ≤ T)
    (φ₀ : H1) (Φ : C(TimeInterval T, H1)) (hWP : IsHeightSchwartzIntegralSolution T φ₀ Φ)
    (ψ : Schwartz) (s : Set.Icc (b : ℝ) (T : ℝ)) :
    schwartzTestL2 ψ (heightStrongRHS b T hb hbT φ₀ Φ s) =
      heightWeakTestRHS T Φ ψ (s : ℝ) := by
  let u := heightSlopeTrajectory T Φ
  let U := mildH2TrajectoryFrom 0 b T hb (h1D1 φ₀) u
  let V := mildD2H2Trajectory 0 b T hb hbT (h1D1 φ₀) u
  let t := includeTimeIntervalFrom b T s
  obtain ⟨_, hD2, hD4⟩ := heightStrong_tail_spatialGraphs b T hb hbT φ₀ Φ hWP s
  have hlinear : schwartzTestL2 (schwartzLinear 0 ψ) (heightValueTrajectory T Φ t) =
      schwartzTestL2 ψ (-h2D1 (U s) - h2D1 (V s)) := by
    simpa only [neg_zero, zero_smul, zero_sub] using
      schwartzTestL2_schwartzLinear 0 ψ (heightValueTrajectory T Φ t)
        (h2D1 (U s)) (h2D1 (V s)) hD2 hD4
  have hnonlinear : schwartzTestL2 ψ (h2ToL2 (h2Mul (U s) (U s))) =
      schwartzTestL1 ψ (productL1 (u t) (u t)) := by
    rw [schwartzTestL2_apply, schwartzTestL1_apply]
    apply integral_congr_ae
    filter_upwards [coeFn_heightStrongTailSquare_eq_productL1 b T hb hbT φ₀ Φ hWP s] with x hx
    exact congrArg (ψ x * ·) hx
  change schwartzTestL2 ψ (-h2ToL2 (h2Mul (U s) (U s)) - h2D1 (U s) - h2D1 (V s)) =
    heightWeakTestRHS T Φ ψ (t : ℝ)
  rw [heightWeakTestRHS_at, ← heightValueTrajectory_apply, ← heightSlopeTrajectory_apply, hlinear,
    ← hnonlinear]
  simp only [map_sub, map_neg]
  abel

/-- Continuous clamping of the height right-hand side to the closed tail interval. -/
def heightStrongRHSExtend (b T : ℝ≥0) (hb : 0 < b) (hbT : b ≤ T)
    (φ₀ : H1) (Φ : C(TimeInterval T, H1)) : C(ℝ, L2) :=
  h2TailInputExtend hbT (heightStrongRHS b T hb hbT φ₀ Φ)

theorem heightStrongRHSExtend_of_mem (b T : ℝ≥0) (hb : 0 < b) (hbT : b ≤ T)
    (φ₀ : H1) (Φ : C(TimeInterval T, H1)) (r : ℝ) (hr : r ∈ Set.Icc (b : ℝ) (T : ℝ)) :
    heightStrongRHSExtend b T hb hbT φ₀ Φ r = heightStrongRHS b T hb hbT φ₀ Φ ⟨r, hr⟩ :=
  h2TailInputExtend_of_mem hbT _ r hr

theorem intervalIntegrable_heightStrongRHSExtend (b T : ℝ≥0) (hb : 0 < b) (hbT : b ≤ T)
    (φ₀ : H1) (Φ : C(TimeInterval T, H1)) (p q : ℝ) :
    IntervalIntegrable (heightStrongRHSExtend b T hb hbT φ₀ Φ : ℝ → L2) volume p q :=
  (heightStrongRHSExtend b T hb hbT φ₀ Φ).continuous.intervalIntegrable p q

/-- The original height trajectory satisfies the actual L² Bochner equation on every
closed positive-time tail, including a tail reduced to a single point. -/
theorem heightValueTrajectory_integralPDE_on_tail (b T : ℝ≥0) (hb : 0 < b) (hbT : b ≤ T)
    (φ₀ : H1) (Φ : C(TimeInterval T, H1)) (hWP : IsHeightSchwartzIntegralSolution T φ₀ Φ)
    (s : Set.Icc (b : ℝ) (T : ℝ)) :
    heightValueTrajectory T Φ (includeTimeIntervalFrom b T s) -
        heightValueTrajectory T Φ (includeTimeIntervalFrom b T (h2TailStartTime hbT)) =
      ∫ r : ℝ in (b : ℝ)..(s : ℝ), heightStrongRHSExtend b T hb hbT φ₀ Φ r := by
  apply l2_eq_of_schwartzTestL2_eq
  intro ψ
  let t := includeTimeIntervalFrom b T s
  let t₀ := includeTimeIntervalFrom b T (h2TailStartTime hbT)
  let W := heightWeakTestRHS T Φ ψ
  have hsInt := intervalIntegrable_heightWeakTestRHS T Φ ψ 0 (s : ℝ)
  have hbInt := intervalIntegrable_heightWeakTestRHS T Φ ψ 0 (b : ℝ)
  have hsWP : schwartzTestL2 ψ (heightValueTrajectory T Φ t) - schwartzTestL2 ψ (h1ToL2 φ₀) =
      ∫ r : ℝ in 0..(s : ℝ), W r := hWP ψ t
  have hbWP : schwartzTestL2 ψ (heightValueTrajectory T Φ t₀) - schwartzTestL2 ψ (h1ToL2 φ₀) =
      ∫ r : ℝ in 0..(b : ℝ), W r := hWP ψ t₀
  calc
    _ = (∫ r : ℝ in 0..(s : ℝ), W r) - ∫ r : ℝ in 0..(b : ℝ), W r := by
      rw [← hsWP, ← hbWP, map_sub]
      abel
    _ = ∫ r : ℝ in (b : ℝ)..(s : ℝ), W r :=
      intervalIntegral.integral_interval_sub_left hsInt hbInt
    _ = ∫ r : ℝ in (b : ℝ)..(s : ℝ), schwartzTestL2 ψ (heightStrongRHSExtend b T hb hbT φ₀ Φ r) := by
      apply intervalIntegral.integral_congr_Ioo_of_le s.property.1
      intro r hr
      have hrTail : r ∈ Set.Icc (b : ℝ) (T : ℝ) := ⟨hr.1.le, hr.2.le.trans s.property.2⟩
      dsimp only
      rw [heightStrongRHSExtend_of_mem b T hb hbT φ₀ Φ r hrTail]
      exact (schwartzTestL2_heightStrongRHS b T hb hbT φ₀ Φ hWP ψ ⟨r, hrTail⟩).symm
    _ = _ := (schwartzTestL2 ψ).intervalIntegral_comp_comm
      (intervalIntegrable_heightStrongRHSExtend b T hb hbT φ₀ Φ (b : ℝ) (s : ℝ))

end KS
