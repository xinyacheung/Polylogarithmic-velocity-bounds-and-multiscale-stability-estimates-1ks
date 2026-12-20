import KS.Stability.Estimates.RealCellOccupation
import KS.Stability.Estimates.ReturnWindowEnergy

open Set Filter MeasureTheory
open scoped NNReal BigOperators Function
namespace KS.Stability

/-- At every elapsed time the whole-line L² mass is bounded by the sum of
the separately maximized cell masses of the same continuous path. -/
theorem whole_mass_from_peaks {ι τ : Type*} [Countable ι] [TopologicalSpace τ]
    [CompactSpace τ] [Nonempty τ] (S : ι → Set ℝ) (hm : ∀ i, MeasurableSet (S i))
    (hd : Pairwise (Disjoint on S)) (hcover : (⋃ i, S i) = univ) (P : C(τ,L2)) :
    let Y := fun i t => ‖blockProjection (S i) (hm i) (P t)‖
    let m := fun i => ⨆ t, Y i t
    Summable (fun i => (m i)^2) → ∀ t,
      (∀ i, (Y i t)^2 ≤ (m i)^2) ∧ ‖P t‖^2 ≤ ∑' i, (m i)^2 := by
  intro Y m hs t
  have hb (i : ι) : (Y i t)^2 ≤ (m i)^2 := by
    have hc : Continuous (Y i) :=
      ((blockProjection (S i) (hm i)).continuous.comp P.continuous).norm
    exact pow_le_pow_left₀ (norm_nonneg _) (le_ciSup (isCompact_range hc).bddAbove t) 2
  obtain ⟨u,hu,_,hMass⟩ := physical_L2_blocks S hm hd hcover (P t)
  have he (i : ι) : u i = blockProjection (S i) (hm i) (P t) :=
    Lp.ext ((hu i).trans (block_projection_ae _ _ _).symm)
  refine ⟨hb,?_⟩
  rw [← hMass.tsum_eq]
  exact hMass.summable.tsum_le_tsum (fun i => by rw [he i]; exact hb i) hs

end KS.Stability