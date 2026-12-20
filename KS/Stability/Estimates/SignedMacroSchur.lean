import KS.Stability.JointWalls.MovingSchur
import KS.Stability.JointWalls.WeightedFarCells

open Set Filter MeasureTheory Finset
namespace KS.Stability

/-- Keep a common contraction factor on near and far spatial blocks.
The physical source and receiver charts may differ. The constant is
independent of how many local blocks the long receiver contains. -/
theorem signed_macro_schur (la da oa lb db ob w : ℝ) (ha : 0<da) (hb : 0<db) (hw : 0<w)
    (U : WallOp) (D : ℝ) (dp : 0≤D)
    (near : ∀ i∈motherGridIndices lb db ob w,∀ j∈motherGridIndices la da oa w,
      (i-j).natAbs≤1 → ∀ p : CellL2,(∀ᵐ x ∂cellMeasure,x∉motherGridCell la da oa w j → p x=0) →
      ‖cellBlock (motherGridCell lb db ob w i) (mother_grid_cell_measurable ..) (U p)‖≤D*‖p‖)
    (far : ∀ i j : ℤ,2≤(i-j).natAbs → ∀ p : CellL2,(∀ᵐ x ∂cellMeasure,x∉motherGridCell la da oa w j → p x=0) →
      ‖cellBlock (motherGridCell lb db ob w i) (mother_grid_cell_measurable ..) (U p)‖≤
        D*(1/2:ℝ)^((i-j).natAbs-1)*‖p‖) : ‖U‖≤9*D := by
  let I := motherGridIndices lb db ob w
  let J := motherGridIndices la da oa w
  let K := fun i j : ℤ => if 2≤(i-j).natAbs then (1/2:ℝ)^((i-j).natAbs-1) else 1
  have HC := half_near_far_clocks 1 zero_le_one
  obtain ⟨ds,cs⟩ := mother_active_grid_cover la da oa w ha hw
  obtain ⟨dr,cr⟩ := mother_active_grid_cover lb db ob w hb hw
  apply joint_wall_rectangular_schur I J _ _ (mother_grid_cell_measurable la da oa w) ds cs
    (mother_grid_cell_measurable lb db ob w) dr cr U (fun i j => D*K i j) (9*D) (by positivity)
  · intro i j
    apply mul_nonneg dp
    dsimp only [K]; split_ifs <;> positivity
  · intro i
    rw [←mul_sum]
    have h : (∑ j∈J,K i j) ≤ 3*(1:ℝ)+6 := HC.1 i J
    linarith only [mul_le_mul_of_nonneg_left h dp]
  · intro j
    rw [←mul_sum]
    have h : (∑ i∈I,K i j) ≤ 3*(1:ℝ)+6 := HC.2 j I
    linarith only [mul_le_mul_of_nonneg_left h dp]
  · intro i hi j hj p hp
    dsimp only [K]
    split_ifs with h
    · exact far i j h p hp
    · simpa only [mul_one] using near i hi j hj (by omega) p hp

theorem signed_macro_davies_decay {E kℓ gain : ℝ} (pos : 0≤E+gain)
    (gap : E+gain+Real.log 2≤kℓ) (n : ℕ) (far : 2≤n) :
    Real.exp (E-kℓ*((n:ℝ)-1)) ≤ Real.exp (-gain)*(1/2:ℝ)^(n-1) := by
  have h := davies_far_half_rate (E+gain) kℓ n pos far gap
  have res := mul_le_mul_of_nonneg_left h (Real.exp_pos (-gain)).le
  rwa [←Real.exp_add,show -gain+(E+gain-kℓ*((n:ℝ)-1))=E-kℓ*((n:ℝ)-1) by ring] at res

end KS.Stability
