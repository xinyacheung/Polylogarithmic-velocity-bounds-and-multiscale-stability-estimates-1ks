import KS.Stability.DeepWings.ActualWingVarianceIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Set Filter MeasureTheory SchwartzMap
open scoped Topology
namespace KS.Stability

/-- A prefix estimate for the actual measured wing variance extends
to the closed terminal face without a future background buffer. The
symmetry reference and cutoff are fixed before the prefix is chosen. -/
theorem PhysicalFiniteHeightLayer.wing_actual_variance_at_closed_end {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) {a b c d M A B : ℝ} (ap : 0<j.a)
    (lo : j.a≤a) (hi : b≤j.b) (ab : a≤b) (cd : c≤d) (Mp : 0≤M) (Ap : 0≤A)
    (m : ℝ→ℝ) (mm : Measurable m) (mcap : ∀ t∈Icc a b,|m t|≤M)
    (ζ : ℝ → ℝ → ℝ) (ζc : ContinuousOn (Function.uncurry ζ) (Icc a b ×ˢ Icc c d)) :
    let U := physicalKSGalileanVelocity φ hφ j.speed j.epoch
    let Q := fun t=>∫ y in c..d,ζ t y*(U t y-m t)^2
    (∀ τ∈Ico a b,(∫ t in a..τ,Q t)≤A+(τ-a)*B) →
    (∫ t in a..b,Q t)≤A+(b-a)*B := by
  intro U Q pre
  rcases eq_or_lt_of_le ab with same|strict
  · subst b
    simpa using Ap
  have int : IntervalIntegrable Q volume a b :=
    j.wing_actual_variance_is_integrable ap lo hi ab cd Mp m mm mcap ζ ζc
  have con : ContinuousOn (fun τ=>∫ t in a..τ,Q t) (Icc a b) := by
    rw [←uIcc_of_le ab]
    exact intervalIntegral.continuousOn_primitive_interval'
      int (by simpa only [uIcc_of_le ab] using (show a∈Icc a b from ⟨le_rfl,ab⟩))
  let F := fun τ=>(∫ t in a..(projIcc a b ab τ : ℝ),Q t)
  have fC : Continuous F := con.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h:=ab)))
    (fun τ=>(projIcc a b ab τ).property)
  let G := fun τ : ℝ=>A+(τ-a)*B
  have gC : Continuous G := continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const)
  have cl : IsClosed {τ | F τ≤G τ} := isClosed_le fC gC
  have sub : Ico a b⊆{τ | F τ≤G τ} := by
    intro τ hτ
    have H := pre τ hτ
    change F τ≤G τ
    simpa only [F,G,projIcc_of_mem ab (Ico_subset_Icc_self hτ)] using H
  have end' : b∈closure (Ico a b) := by
    rw [closure_Ico strict.ne]
    exact ⟨ab,le_rfl⟩
  have done := (closure_minimal sub cl) end'
  change F b≤G b at done
  simpa only [F,G,projIcc_of_mem ab (show b∈Icc a b from ⟨ab,le_rfl⟩)] using done

end KS.Stability
