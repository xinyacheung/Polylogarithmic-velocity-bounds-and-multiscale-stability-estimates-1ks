module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Tactic.Linarith

/-! # Fubini on a time triangle for a continuous scalar kernel -/

@[expose] public section
noncomputable section
open MeasureTheory
attribute [local instance] Classical.propDecidable

namespace KS

def lowerTimeTriangle : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}

theorem measurableSet_lowerTimeTriangle : MeasurableSet lowerTimeTriangle :=
  (isClosed_le continuous_snd continuous_fst).measurableSet

def timeTriangleIndicator (K : C(ℝ × ℝ, ℂ)) (r s : ℝ) : ℂ :=
  lowerTimeTriangle.indicator K (r, s)

theorem integrableOn_timeTriangleIndicator (K : C(ℝ × ℝ, ℂ)) (b t : ℝ) (hbt : b ≤ t) :
    IntegrableOn (Function.uncurry (timeTriangleIndicator K)) (Set.uIoc b t ×ˢ Set.uIoc b t) := by
  have hK : IntegrableOn (K : ℝ × ℝ → ℂ) (Set.Icc b t ×ˢ Set.Icc b t) :=
    ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) K.continuous.continuousOn
  rw [Set.uIoc_of_le hbt]
  exact (hK.indicator measurableSet_lowerTimeTriangle).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

theorem integral_indicator_Ici_of_mem {b s t : ℝ} (hs : s ∈ Set.Icc b t) (g : ℝ → ℂ) :
    (∫ r : ℝ in b..t, (Set.Ici s).indicator g r) = ∫ r : ℝ in s..t, g r := by
  have hlength : t - s ∈ Set.Icc (0 : ℝ) (t - b) :=
    ⟨sub_nonneg.mpr hs.2, sub_le_sub_left hs.1 t⟩
  calc
    (∫ r : ℝ in b..t, (Set.Ici s).indicator g r) =
        ∫ x : ℝ in 0..(t - b), (Set.Ici s).indicator g (t - x) := by
      rw [intervalIntegral.integral_comp_sub_left ((Set.Ici s).indicator g) t, sub_sub_cancel, sub_zero]
    _ = ∫ x : ℝ in 0..(t - b), (Set.Iic (t - s)).indicator (fun y => g (t - y)) x := by
      apply intervalIntegral.integral_congr
      intro x _
      have hmem : s ≤ t - x ↔ x ≤ t - s := by
        constructor <;> intro h <;> linarith only [h]
      simp only [Set.indicator_apply, Set.mem_Ici, Set.mem_Iic, hmem]
    _ = ∫ x : ℝ in 0..(t - s), g (t - x) := intervalIntegral.integral_indicator hlength
    _ = ∫ r : ℝ in s..t, g r := by
      rw [intervalIntegral.integral_comp_sub_left g t, sub_sub_cancel, sub_zero]

theorem intervalIntegral_timeTriangle_swap (K : C(ℝ × ℝ, ℂ)) (b t : ℝ) (hbt : b ≤ t) :
    (∫ r : ℝ in b..t, ∫ s : ℝ in b..r, K (r, s)) =
      ∫ s : ℝ in b..t, ∫ r : ℝ in s..t, K (r, s) := by
  calc
    (∫ r : ℝ in b..t, ∫ s : ℝ in b..r, K (r, s)) =
        ∫ r : ℝ in b..t, ∫ s : ℝ in b..t, timeTriangleIndicator K r s := by
      apply intervalIntegral.integral_congr
      intro r hr
      have hr' : r ∈ Set.Icc b t := Set.uIcc_of_le hbt ▸ hr
      exact (intervalIntegral.integral_indicator (f := fun s => K (r, s)) hr').symm
    _ = ∫ s : ℝ in b..t, ∫ r : ℝ in b..t, timeTriangleIndicator K r s :=
      intervalIntegral_intervalIntegral_swap (integrableOn_timeTriangleIndicator K b t hbt)
    _ = ∫ s : ℝ in b..t, ∫ r : ℝ in s..t, K (r, s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      have hs' : s ∈ Set.Icc b t := Set.uIcc_of_le hbt ▸ hs
      exact integral_indicator_Ici_of_mem hs' (fun r => K (r, s))

end KS
