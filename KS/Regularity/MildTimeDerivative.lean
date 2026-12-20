module

public import KS.MildSolutions.MildIntegralPDE
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Time differentiability of the original L² trajectory on the open positive interval -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped NNReal Topology

namespace KS

theorem IsWeightedMildSolution.eventuallyEq_integralPDE_on_tail (η : ℝ) (b T : ℝ≥0)
    (hb : 0 < b) (hbT : b ≤ T) (f : L2) (u : Trajectory T)
    (hu : IsWeightedMildSolution η T f u) (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioo (b : ℝ) (T : ℝ)) :
    trajectoryExtend T u =ᶠ[𝓝 t₀] fun t =>
      u (includeTimeIntervalFrom b T (h2TailStartTime hbT)) +
        ∫ s : ℝ in (b : ℝ)..t, mildPDERHSExtend η b T hb hbT f u s := by
  filter_upwards [Ioo_mem_nhds ht₀.1 ht₀.2] with t ht
  have htTail : t ∈ Set.Icc (b : ℝ) (T : ℝ) := ⟨ht.1.le, ht.2.le⟩
  have htFull : t ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨b.property.trans htTail.1, htTail.2⟩
  rw [trajectoryExtend_of_mem T u t htFull]
  exact (sub_eq_iff_eq_add.mp (hu.integralPDE_on_tail η b T hb hbT f u ⟨t, htTail⟩)).trans (add_comm _ _)

theorem IsWeightedMildSolution.hasDerivAt_trajectoryExtend_on_tail (η : ℝ) (b T : ℝ≥0)
    (hb : 0 < b) (hbT : b ≤ T) (f : L2) (u : Trajectory T)
    (hu : IsWeightedMildSolution η T f u) (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioo (b : ℝ) (T : ℝ)) :
    HasDerivAt (trajectoryExtend T u) (mildPDERHSExtend η b T hb hbT f u t₀) t₀ := by
  let R := mildPDERHSExtend η b T hb hbT f u
  have h := intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_mildPDERHSExtend η b T hb hbT f u t₀)
    (R.continuous.stronglyMeasurableAtFilter volume (𝓝 t₀)) R.continuous.continuousAt
  exact (h.const_add (u (includeTimeIntervalFrom b T (h2TailStartTime hbT)))).congr_of_eventuallyEq
    (hu.eventuallyEq_integralPDE_on_tail η b T hb hbT f u t₀ ht₀)

theorem IsWeightedMildSolution.hasDerivAt_trajectoryExtend_on_tail_apply (η : ℝ) (b T : ℝ≥0)
    (hb : 0 < b) (hbT : b ≤ T) (f : L2) (u : Trajectory T)
    (hu : IsWeightedMildSolution η T f u) (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioo (b : ℝ) (T : ℝ)) :
    HasDerivAt (trajectoryExtend T u) (mildPDERHS η b T hb hbT f u ⟨t₀, ht₀.1.le, ht₀.2.le⟩) t₀ := by
  simpa only [mildPDERHSExtend_of_mem η b T hb hbT f u t₀ ⟨ht₀.1.le, ht₀.2.le⟩] using
    hu.hasDerivAt_trajectoryExtend_on_tail η b T hb hbT f u t₀ ht₀

theorem IsWeightedMildSolution.hasDerivAt_trajectoryExtend (η : ℝ) (T : ℝ≥0)
    (f : L2) (u : Trajectory T) (hu : IsWeightedMildSolution η T f u)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) (T : ℝ)) :
    ∃ (b : ℝ≥0) (hb : 0 < b) (hbT : b ≤ T), (b : ℝ) < t₀ ∧
      HasDerivAt (trajectoryExtend T u) (mildPDERHSExtend η b T hb hbT f u t₀) t₀ := by
  let b : ℝ≥0 := ⟨t₀ / 2, (half_pos ht₀.1).le⟩
  have hb : 0 < b := half_pos ht₀.1
  have hbt : (b : ℝ) < t₀ := half_lt_self ht₀.1
  have hbT : b ≤ T := (hbt.trans ht₀.2).le
  exact ⟨b, hb, hbT, hbt, hu.hasDerivAt_trajectoryExtend_on_tail η b T hb hbT f u t₀ ⟨hbt, ht₀.2⟩⟩

theorem IsWeightedMildSolution.differentiableOn_trajectoryExtend (η : ℝ) (T : ℝ≥0)
    (f : L2) (u : Trajectory T) (hu : IsWeightedMildSolution η T f u) :
    DifferentiableOn ℝ (trajectoryExtend T u) (Set.Ioo (0 : ℝ) (T : ℝ)) := by
  intro t ht
  obtain ⟨b, hb, hbT, hbt, hderiv⟩ := hu.hasDerivAt_trajectoryExtend η T f u t ht
  exact hderiv.differentiableAt.differentiableWithinAt

theorem IsWeightedMildSolution.continuousOn_deriv_trajectoryExtend (η : ℝ) (T : ℝ≥0)
    (f : L2) (u : Trajectory T) (hu : IsWeightedMildSolution η T f u) :
    ContinuousOn (deriv (trajectoryExtend T u)) (Set.Ioo (0 : ℝ) (T : ℝ)) := by
  intro t ht
  obtain ⟨b, hb, hbT, hbt, _⟩ := hu.hasDerivAt_trajectoryExtend η T f u t ht
  have hlocal : deriv (trajectoryExtend T u) =ᶠ[𝓝 t] mildPDERHSExtend η b T hb hbT f u := by
    filter_upwards [Ioo_mem_nhds hbt ht.2] with s hs
    exact (hu.hasDerivAt_trajectoryExtend_on_tail η b T hb hbT f u s hs).deriv
  exact ((mildPDERHSExtend η b T hb hbT f u).continuous.continuousAt.congr_of_eventuallyEq hlocal).continuousWithinAt

theorem IsWeightedMildSolution.contDiffOn_trajectoryExtend (η : ℝ) (T : ℝ≥0)
    (f : L2) (u : Trajectory T) (hu : IsWeightedMildSolution η T f u) :
    ContDiffOn ℝ 1 (trajectoryExtend T u) (Set.Ioo (0 : ℝ) (T : ℝ)) := by
  have hopen : IsOpen (Set.Ioo (0 : ℝ) (T : ℝ)) := isOpen_Ioo
  refine (contDiffOn_one_iff_derivWithin hopen.uniqueDiffOn).mpr
    ⟨hu.differentiableOn_trajectoryExtend η T f u, ?_⟩
  exact (hu.continuousOn_deriv_trajectoryExtend η T f u).congr fun t ht =>
    derivWithin_of_isOpen hopen ht

end KS
