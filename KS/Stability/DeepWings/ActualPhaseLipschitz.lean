import KS.Stability.DeepWings.ActualFrozenPhaseTime
import Mathlib.Analysis.BoundedVariation
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology
namespace KS.Stability

/-- A common time modulus of the actual frozen-profile energies passes
to their minimum. In particular its differentiability can be used
without a time derivative of a selected phase. -/
theorem actual_deep_wing_phase_inf_lipschitz {ι : Type*} [Nonempty ι]
    (φ : H1) (realφ : star (h1ToL2 φ)=h1ToL2 φ) (a b c d : ℝ) (K : ℝ≥0)
    (ζ : ℝ → ℝ → ℝ) (S : ι → ℝ → ℝ → ℝ) :
    let U := physicalKSHeightSlope φ realφ
    let F := fun i t => ∫ x in c..d,ζ t x*(U t x-S i t x)^2/2
    let E := fun t => sInf (range (fun i => F i t))
    (∀ t∈Icc a b,BddBelow (range (fun i => F i t))) →
    (∀ i,LipschitzOnWith K (F i) (Icc a b)) →
    LipschitzOnWith K E (Icc a b) := by
  intro U F E bd lip
  have C (t s : ℝ) (ht : t∈Icc a b) (hs : s∈Icc a b) :
      E t≤E s+(K:ℝ)*|t-s| := by
    have H : E t-(K:ℝ)*|t-s|≤E s := by
      apply le_csInf (Set.range_nonempty _)
      rintro _ ⟨i,rfl⟩
      have L := (lipschitzOnWith_iff_dist_le_mul.mp (lip i)) t ht s hs
      simp only [Real.dist_eq] at L
      have D := (le_abs_self (F i t-F i s)).trans L
      have low : E t≤F i t := csInf_le (bd t ht) ⟨i,rfl⟩
      linarith only [D,low]
    linarith only [H]
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro t ht s hs
  rw [Real.dist_eq,Real.dist_eq,abs_le]
  have L := C s t hs ht
  rw [abs_sub_comm s t] at L
  exact ⟨by linarith only [L],by linarith only [C t s ht hs]⟩

end KS.Stability
