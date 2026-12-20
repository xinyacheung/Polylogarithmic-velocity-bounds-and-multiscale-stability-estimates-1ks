module

public import KS.Regularity.HeightStrongTime
public import KS.MildSolutions.GlobalHeightProperties

/-! # Strong positive-time equations for the original global height -/

@[expose] public section
noncomputable section
open MeasureTheory Filter SchwartzMap LineDeriv
open scoped NNReal Topology

namespace KS

/-- The original global height regarded as an H¹-valued function of real time. -/
def globalHeightTimeExtend (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) : C(ℝ, H1) :=
  (globalHeight φ₀ hφ).comp ContinuousMap.realToNNReal

theorem globalHeightTimeExtend_apply (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (r : ℝ) :
    globalHeightTimeExtend φ₀ hφ r = globalHeight φ₀ hφ (Real.toNNReal r) :=
  rfl

theorem globalHeightTimeExtend_of_nonneg (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀)
    (r : ℝ) (hr : 0 ≤ r) :
    globalHeightTimeExtend φ₀ hφ r = globalHeight φ₀ hφ ⟨r, hr⟩ := by
  rw [globalHeightTimeExtend_apply, Real.toNNReal_of_nonneg hr]
  rfl

theorem globalHeightTimeExtend_initial (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) :
    globalHeightTimeExtend φ₀ hφ 0 = φ₀ := by
  rw [globalHeightTimeExtend_of_nonneg φ₀ hφ 0 le_rfl]
  exact globalHeight_initial φ₀ hφ

theorem globalHeightTimeExtend_eventuallyEq (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀)
    (T : ℝ≥0) (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) (T : ℝ)) :
    (globalHeightTimeExtend φ₀ hφ : ℝ → H1) =ᶠ[𝓝 r]
      heightH1TimeExtend T (globalHeightRestriction T (globalHeight φ₀ hφ)) := by
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
  have ht' : t ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨ht.1.le, ht.2.le⟩
  rw [globalHeightTimeExtend_of_nonneg φ₀ hφ t ht.1.le, heightH1TimeExtend_apply,
    Set.projIcc_of_mem (a := (0 : ℝ)) (b := (T : ℝ)) T.property ht', globalHeightRestriction_apply]
  rfl

theorem hasDerivAt_globalHeightTimeExtend_on_tail (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (b T : ℝ≥0) (hb : 0 < b) (hbT : b ≤ T)
    (r : ℝ) (hr : r ∈ Set.Ioo (b : ℝ) (T : ℝ)) :
    let Φ := globalHeightRestriction T (globalHeight φ₀ hφ)
    let s : Set.Icc (b : ℝ) (T : ℝ) := ⟨r, hr.1.le, hr.2.le⟩
    HasDerivAt (fun t : ℝ => h1ToL2 (globalHeightTimeExtend φ₀ hφ t))
        (heightStrongRHS b T hb hbT φ₀ Φ s) r ∧
      HasDerivAt (globalHeightTimeExtend φ₀ hφ : ℝ → H1)
        (heightStrongH1RHS b T hb hbT φ₀ Φ s) r := by
  let Φ := globalHeightRestriction T (globalHeight φ₀ hφ)
  have hWP := globalHeight_schwartzIntegral φ₀ hφ T
  have hlocal := globalHeightTimeExtend_eventuallyEq φ₀ hφ T r ⟨b.property.trans_lt hr.1, hr.2⟩
  have hH1 := hasDerivAt_heightH1TimeExtend_on_tail b T hb hbT φ₀ Φ hWP r hr
  have hL2 := hasDerivAt_heightValueTrajectoryExtend_on_tail_apply b T hb hbT φ₀ Φ hWP r hr
  refine ⟨hL2.congr_of_eventuallyEq ?_, hH1.congr_of_eventuallyEq hlocal⟩
  filter_upwards [hlocal] with t ht
  exact (congrArg h1ToL2 ht).trans (h1ToL2_heightH1TimeExtend T Φ t)

/-- At each positive time, the original global height solves the physical equation in L²,
with its H¹ derivative given by the graph lift of the height and slope right-hand sides. -/
theorem globalHeight_strongPDE (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀)
    (τ : ℝ≥0) (hτ : 0 < τ) :
    let T := τ + 1
    let b := τ / 2
    let hb : 0 < b := half_pos hτ
    let hbτ : b < τ := half_lt_self hτ
    let hτT : τ < T := lt_add_of_pos_right τ zero_lt_one
    let hbT : b ≤ T := (hbτ.trans hτT).le
    let s : Set.Icc (b : ℝ) (T : ℝ) := ⟨(τ : ℝ), hbτ.le, hτT.le⟩
    let H := globalHeight φ₀ hφ
    let Φ := globalHeightRestriction T H
    let u := heightSlopeTrajectory T Φ
    let U := mildH2TrajectoryFrom 0 b T hb (h1D1 φ₀) u
    let V := mildD2H2Trajectory 0 b T hb hbT (h1D1 φ₀) u
    let R := -h2ToL2 (h2Mul (U s) (U s)) - h2D1 (U s) - h2D1 (V s)
    let Q := heightStrongH1RHS b T hb hbT φ₀ Φ s
    let A := (h1ToL2 (H τ) : 𝓢'(ℝ, ℂ))
    HasDerivAt (fun r : ℝ => h1ToL2 (globalHeightTimeExtend φ₀ hφ r)) R (τ : ℝ) ∧
      HasDerivAt (globalHeightTimeExtend φ₀ hφ : ℝ → H1) Q (τ : ℝ) ∧
      deriv (fun r : ℝ => h1ToL2 (globalHeightTimeExtend φ₀ hφ r)) (τ : ℝ) = R ∧
      deriv (globalHeightTimeExtend φ₀ hφ : ℝ → H1) (τ : ℝ) = Q ∧
      h2ToL2 (U s) = globalSolution (h1D1 φ₀) (h1D1_star_fixed φ₀ hφ) τ ∧
      (h2D1 (U s) : 𝓢'(ℝ, ℂ)) = ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} A) ∧
      (h2D1 (V s) : 𝓢'(ℝ, ℂ)) = ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} A))) := by
  let T := τ + 1
  let b := τ / 2
  have hb : 0 < b := half_pos hτ
  have hbτ : b < τ := half_lt_self hτ
  have hτT : τ < T := lt_add_of_pos_right τ zero_lt_one
  have hbT : b ≤ T := (hbτ.trans hτT).le
  let s : Set.Icc (b : ℝ) (T : ℝ) := ⟨(τ : ℝ), hbτ.le, hτT.le⟩
  let H := globalHeight φ₀ hφ
  let Φ := globalHeightRestriction T H
  let u := heightSlopeTrajectory T Φ
  let t := includeTimeIntervalFrom b T s
  have htime : timeNNReal t = τ := Subtype.ext rfl
  have hheight : heightValueTrajectory T Φ t = h1ToL2 (H τ) := by
    change h1ToL2 (globalHeightRestriction T H t) = _
    rw [globalHeightRestriction_apply, htime]
  have hslope : u t = globalSolution (h1D1 φ₀) (h1D1_star_fixed φ₀ hφ) τ := by
    change h1D1 (globalHeightRestriction T H t) = _
    rw [globalHeightRestriction_apply, htime, globalHeight_slope]
  have hWP := globalHeight_schwartzIntegral φ₀ hφ T
  obtain ⟨hU, h₂, h₄⟩ := heightStrong_tail_spatialGraphs b T hb hbT φ₀ Φ hWP s
  obtain ⟨ha, hQ⟩ := hasDerivAt_globalHeightTimeExtend_on_tail φ₀ hφ b T hb hbT (τ : ℝ) ⟨hbτ, hτT⟩
  rw [heightStrongRHS_apply] at ha
  rw [hheight] at h₂ h₄
  exact ⟨ha, hQ, ha.deriv, hQ.deriv, hU.trans hslope, h₂, h₄⟩

theorem contDiffOn_globalHeightTimeExtend (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) :
    ContDiffOn ℝ 1 (globalHeightTimeExtend φ₀ hφ : ℝ → H1) (Set.Ioi 0) := by
  intro r hr
  have hr₀ : 0 < r := hr
  let T : ℝ≥0 := ⟨r + 1, add_nonneg hr₀.le zero_le_one⟩
  have hrT : r ∈ Set.Ioo (0 : ℝ) (T : ℝ) := ⟨hr₀, lt_add_of_pos_right r zero_lt_one⟩
  have hfinite := contDiffOn_heightH1TimeExtend T φ₀ (globalHeightRestriction T (globalHeight φ₀ hφ))
    (globalHeight_schwartzIntegral φ₀ hφ T)
  have hAt := hfinite.contDiffAt (Ioo_mem_nhds hrT.1 hrT.2)
  have hglobal := hAt.congr_of_eventuallyEq (globalHeightTimeExtend_eventuallyEq φ₀ hφ T r hrT)
  exact hglobal.contDiffWithinAt

theorem contDiffOn_h1ToL2_globalHeightTimeExtend (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) :
    ContDiffOn ℝ 1 (fun r : ℝ => h1ToL2 (globalHeightTimeExtend φ₀ hφ r)) (Set.Ioi 0) :=
  (h1ToL2.restrictScalars ℝ).contDiff.fun_comp_contDiffOn (contDiffOn_globalHeightTimeExtend φ₀ hφ)

end KS
