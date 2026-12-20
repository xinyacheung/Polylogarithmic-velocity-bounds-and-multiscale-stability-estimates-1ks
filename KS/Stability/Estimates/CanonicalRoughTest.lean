import KS.Stability.Estimates.PlaneSliceAxes
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- The absolutely continuous one-dimensional slices determine all
three distributional derivative slots of the compact test. -/
theorem canonical_rough_approximation (a b : ℝ) (q : TestPlane → ℝ)
    (hq : Continuous q) (hqx : Continuous (planeY q))
    (M : ℝ) (hb : ∀ z,|q z|≤M) (Kx Kxx Kt : ℝ≥0)
    (hx : ∀ t,LipschitzWith Kx (fun y => q (t,y)))
    (hxx : ∀ t,LipschitzWith Kxx (fun y => planeY q (t,y)))
    (ht : ∀ y,LipschitzWith Kt (fun t => q (t,y))) :
    let j : Fin 3 → TestPlane → ℝ := ![q,planeY q,planeY (planeY q)]
    ∃ B : ℝ,Nonempty (FourSlotApproximation a b B j (planeT q)) := by
  intro j
  obtain ⟨⟨D₀⟩,hm₁,H₁⟩ := plane_y_axis q hq Kx hx
  obtain ⟨⟨D₁⟩,hm₂,H₂⟩ := plane_y_axis _ hqx Kxx hxx
  obtain ⟨⟨Dt⟩,hmt,Ht⟩ := plane_t_axis q hq Kt ht
  let B := max (max M (Kx:ℝ)) (max (Kxx:ℝ) (Kt:ℝ))
  have jM (i : Fin 3) : Measurable (j i) := by
    fin_cases i
    · exact hq.measurable
    · exact hm₁
    · exact hm₂
  have jB (i : Fin 3) (z : TestPlane) : |j i z|≤B := by
    fin_cases i
    · exact (hb z).trans ((le_max_left ..).trans (le_max_left ..))
    · exact (H₁ z).trans ((le_max_right ..).trans (le_max_left ..))
    · exact (H₂ z).trans ((le_max_left ..).trans (le_max_right ..))
  exact ⟨B,four_slot_approximation_exists a b B j (planeT q) jM hmt hq jB
    (fun z => (Ht z).trans ((le_max_right ..).trans (le_max_right ..))) D₀ D₁ Dt⟩
end KS.Stability