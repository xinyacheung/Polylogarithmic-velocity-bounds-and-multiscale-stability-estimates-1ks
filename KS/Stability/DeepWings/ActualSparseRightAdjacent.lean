import KS.Stability.DeepWings.ActualSparseAdjacent
open Set
namespace KS.Stability

/-- At the right endpoint of an encounter, the last lower-position
label and its immediate successor retain the precise right position. -/
theorem actual_deep_wing_sparse_right_adjacent (I : Finset ℤ) (Z : ℤ → ℝ)
    (mono : MonotoneOn Z (I : Set ℤ)) {i j : ℤ}
    (hi : i∈I) (hj : j∈I) (lt : Z i<Z j) :
    ∃ k∈I,Z (deepWingSuccessor I k)=Z j ∧ Z k<Z (deepWingSuccessor I k) ∧
      Z (deepWingSuccessor I k)-Z k≤Z j-Z i := by
  let L := I.filter fun k => Z k<Z j
  have ne : L.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,lt⟩⟩
  let k := L.max' ne
  obtain ⟨ki,kl⟩ := Finset.mem_filter.mp (Finset.max'_mem L ne)
  have ik : i≤k := Finset.le_max' L i (Finset.mem_filter.mpr ⟨hi,lt⟩)
  have kj : k<j := by
    by_contra! h
    exact (not_le_of_gt kl) (mono hj ki h)
  have right : (I.filter fun r => k<r).Nonempty := ⟨j,Finset.mem_filter.mpr ⟨hj,kj⟩⟩
  let next := deepWingSuccessor I k
  have next_def : next=(I.filter fun r => k<r).min' right := by
    simp only [next,deepWingSuccessor,dite_eq_left right]
  have next_mem : next∈I.filter fun r => k<r := next_def.symm ▸ Finset.min'_mem _ right
  obtain ⟨nI,kn⟩ := Finset.mem_filter.mp next_mem
  have order : next≤j := next_def.symm ▸ Finset.min'_le _ j (Finset.mem_filter.mpr ⟨hj,kj⟩)
  have eql : Z next=Z j := by
    apply le_antisymm (mono nI hj order)
    by_contra! e
    exact kn.not_ge (Finset.le_max' L next (Finset.mem_filter.mpr ⟨nI,e⟩))
  exact ⟨k,ki,eql,eql.symm ▸ kl,sub_le_sub eql.le (mono hi ki ik)⟩

end KS.Stability
