import KS.Stability.Estimates.MotherGridSchur
import KS.Stability.Estimates.MotherGridInactive
import KS.Stability.Estimates.PiecewisePhysicalFarCells
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct Function
namespace KS.Stability
/-- The receiving and source active grids can change with the wall chart.
Both are counted in their own square-mass identity. -/
theorem joint_wall_rectangular_schur (I J : Finset ℤ) (Rcv S : ℤ → Set ℝ)
    (hm : ∀ j,MeasurableSet (S j)) (hd : Pairwise (Disjoint on S))
    (hc : ∀ᵐ x ∂cellMeasure,∃ j∈J,x∈S j)
    (rim : ∀ i,MeasurableSet (Rcv i)) (rid : Pairwise (Disjoint on Rcv))
    (ric : ∀ᵐ x ∂cellMeasure,∃ i∈I,x∈Rcv i)
    (U : CellL2 →L[ℝ] CellL2) (K : ℤ → ℤ → ℝ) (R : ℝ) (hR : 0≤R)
    (hK : ∀ i j,0≤K i j)
    (hrow : ∀ i,∑ j∈J,K i j≤R) (hcol : ∀ j,∑ i∈I,K i j≤R)
    (hblock : ∀ i∈I,∀ j∈J,∀ (p : CellL2),(∀ᵐ x ∂cellMeasure,x∉S j → p x=0) →
      ‖cellBlock (Rcv i) (rim i) (U p)‖≤K i j*‖p‖) : ‖U‖≤R := by
  apply U.opNorm_le_bound hR
  intro p
  let u := fun j => cellBlock (S j) (hm j) p
  obtain ⟨HP,HM⟩ := cell_finite_partition J S hm hd hc p
  obtain ⟨_,HN⟩ := cell_finite_partition I Rcv rim rid ric (U p)
  have hu : U p=∑ j∈J,U (u j) := by rw [← HP,map_sum]
  have hs (j : ℤ) : ∀ᵐ x ∂cellMeasure,x∉S j → u j x=0 := by
    filter_upwards [cell_block_ae (S j) (hm j) p] with x hx hn
    exact hx.trans (Set.indicator_of_notMem hn _)
  have H := block_schur_fin I J K R R hR (fun j => ‖u j‖)
    (fun i => ‖cellBlock (Rcv i) (rim i) (U p)‖) hK (by
      intro i hi
      refine ⟨norm_nonneg _,?_⟩
      rw [hu,cell_block_finset_sum]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j hj => hblock i hi j hj (u j) (hs j)))) hrow hcol
  change (∑ i∈I,‖cellBlock (Rcv i) (rim i) (U p)‖^2)≤
    (R*R)*(∑ j∈J,‖cellBlock (S j) (hm j) p‖^2) at H
  rw [HN,HM] at H
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hR (norm_nonneg _))).mp
  nlinarith only [H]

/-- Single row/column sum, with genuinely different initial and final
charts. The number of active source or receiver leaves does not enter. -/
theorem joint_wall_mother_schur (la da oa lb db ob w : ℝ) (ha : 0<da) (hb : 0<db) (hw : 0<w)
    (U : WallOp) (B C : ℝ) (hB : 0≤B) (hC : 0≤C)
    (near : ∀ i∈motherGridIndices lb db ob w,∀ j∈motherGridIndices la da oa w,
      (i-j).natAbs≤1 → ∀ p : CellL2,(∀ᵐ x ∂cellMeasure,x∉motherGridCell la da oa w j → p x=0) →
      ‖cellBlock (motherGridCell lb db ob w i) (mother_grid_cell_measurable ..) (U p)‖≤(Real.exp B+C)*‖p‖)
    (far : ∀ i j : ℤ,2≤(i-j).natAbs → ∀ p : CellL2,(∀ᵐ x ∂cellMeasure,x∉motherGridCell la da oa w j → p x=0) →
      ‖cellBlock (motherGridCell lb db ob w i) (mother_grid_cell_measurable ..) (U p)‖≤(1/2:ℝ)^((i-j).natAbs-1)*‖p‖) :
    ‖U‖≤Real.exp (B+Real.log (9+3*C)) := by
  let I := motherGridIndices lb db ob w
  let J := motherGridIndices la da oa w
  let N := Real.exp B+C
  let K := fun i j : ℤ => if 2≤(i-j).natAbs then (1/2:ℝ)^((i-j).natAbs-1) else N
  obtain ⟨ds,cs⟩ := mother_active_grid_cover la da oa w ha hw
  obtain ⟨dr,cr⟩ := mother_active_grid_cover lb db ob w hb hw
  have hn : 0≤N := add_nonneg (Real.exp_pos _).le hC
  have hK : ∀ i j,0≤K i j := by intro i j; dsimp only [K]; split_ifs <;> positivity
  have HC := half_near_far_clocks N hn
  have H := joint_wall_rectangular_schur I J _ _ (mother_grid_cell_measurable la da oa w) ds cs
    (mother_grid_cell_measurable lb db ob w) dr cr U K (3*N+6) (by positivity) hK
    (fun i => HC.1 i J) (fun j => HC.2 j I) (by
      intro i hi j hj p hp
      dsimp only [K]
      split_ifs with h
      · exact far i j h p hp
      · exact near i hi j hj (by omega) p hp)
  rw [Real.exp_add,Real.exp_log (by positivity)]
  dsimp only [N] at H
  nlinarith only [H,Real.one_le_exp hB,mul_nonneg hC (sub_nonneg.mpr (Real.one_le_exp hB))]
end KS.Stability