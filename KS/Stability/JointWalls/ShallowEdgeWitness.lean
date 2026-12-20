import KS.Stability.JointWalls.StoppedBlock
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- A boundary grid cell may have its midpoint outside the mother.
A genuine interior physical terminal site always lies within half a mesh. -/
theorem joint_wall_shallow_edge_witness (l d origin ℓ : ℝ) (i : ℤ)
    (hd : 0<d) (hℓ : 0<ℓ) (active : i∈motherGridIndices l d origin ℓ) :
    ∃ x∈Ioo l (l+d), |(origin+(i:ℝ)*ℓ+ℓ/2)-x|≤ℓ/2 := by
  obtain ⟨hl,hr⟩ := (Finset.mem_filter.mp active).2
  have room : max l (origin+(i:ℝ)*ℓ)<min (l+d) (origin+((i:ℝ)+1)*ℓ) :=
    max_lt (lt_min (lt_add_of_pos_right _ hd) hr) (lt_min hl (by linarith only [hℓ]))
  obtain ⟨x,lo,hi⟩ := exists_between room
  have xl := (le_max_right ..).trans lo.le
  have xr := hi.le.trans (min_le_right ..)
  exact ⟨x,⟨(le_max_left ..).trans_lt lo,hi.trans_le (min_le_left ..)⟩,
    abs_le.mpr ⟨by linarith only [xr],by linarith only [xl]⟩⟩
end KS.Stability