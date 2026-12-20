import KS.Stability.DeepWings.ActualEncounterClock
open Set Filter MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace KS.Stability

/-- All repeated near encounters in one receiving tube are covered by
a fixed finite family of neighboring labels. The cost uses the size of
that family once. No number of pairwise meetings enters the formula. -/
theorem actual_deep_wing_encounter_union {ι : Type*} (I : Finset ι)
    {a b L W A ρ : ℝ} (ab : a≤b) (Lp : 0<L) (Wp : 0≤W) (Ap : 0<A) (rp : 0≤ρ)
    (X Y : ι → ℝ → ℝ) (Kx Ky : ι → ℝ≥0)
    (xL : ∀ i∈I,LipschitzWith (Kx i) (X i)) (yL : ∀ i∈I,LipschitzWith (Ky i) (Y i))
    (order : ∀ i∈I,X i a≤Y i a ∧ X i b≤Y i b)
    (bad : ι → Set ℝ) (bm : ∀ i∈I,MeasurableSet (bad i)) :
    let D := fun i t => Y i t-X i t
    let μ := (volume : Measure ℝ).restrict (Ioc a b)
    (∀ i∈I,∀ᵐ t ∂μ,deriv (D i) t≤D i t/L+ρ) →
    (∀ i∈I,∀ᵐ t ∂μ,t∈bad i → D i t<W ∧ deriv (D i) t≤-A) →
    MeasurableSet (⋃ i∈I,bad i) ∧
      A*μ.real (⋃ i∈I,bad i)≤I.card*(W+(b-a)*(W/L+ρ)) := by
  intro D μ base active
  have Q : μ Set.univ≠∞ := by
    dsimp only [μ]
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  let inst : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr Q⟩
  refine ⟨I.measurableSet_biUnion bm,?_⟩
  calc
    _ ≤ A*(∑ i∈I,μ.real (bad i)) := mul_le_mul_of_nonneg_left
      (measureReal_biUnion_finset_le I bad) Ap.le
    _ = ∑ i∈I,A*μ.real (bad i) := Finset.mul_sum ..
    _ ≤ ∑ _i∈I,(W+(b-a)*(W/L+ρ)) := Finset.sum_le_sum (fun i hi =>
      actual_deep_wing_one_edge_clock ab Lp Wp Ap rp (X i) (Y i) (Kx i) (Ky i)
        (xL i hi) (yL i hi) (order i hi) (bad i) (bm i hi) (base i hi) (active i hi))
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]

end KS.Stability
