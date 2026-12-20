import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Order.Basic
open Set
namespace KS.Stability

/-- On the fixed sparse label set, use the immediate successor. The
default at the last label has zero spacing and never creates a charge. -/
noncomputable def deepWingSuccessor (I : Finset ℤ) (i : ℤ) : ℤ :=
  if h : (I.filter fun j => i<j).Nonempty then (I.filter fun j => i<j).min' h else i

theorem deepWingSuccessor_mem {I : Finset ℤ} {i : ℤ} (hi : i∈I) :
    deepWingSuccessor I i∈I ∧ i≤deepWingSuccessor I i := by
  classical
  unfold deepWingSuccessor
  split
  next h =>
    obtain ⟨hm,lt⟩ := Finset.mem_filter.mp (Finset.min'_mem _ h)
    exact ⟨hm,lt.le⟩
  next => exact ⟨hi,le_rfl⟩

/-- A pair of different positions represented in the sparse label set
always crosses a consecutive sparse edge with exactly the same left
position, even if fine-grid labels fill the intervening space. -/
theorem actual_deep_wing_sparse_adjacent (I : Finset ℤ) (Z : ℤ → ℝ)
    (mono : MonotoneOn Z (I : Set ℤ)) {i j : ℤ}
    (hi : i∈I) (hj : j∈I) (lt : Z i<Z j) :
    ∃ k∈I,Z k=Z i ∧ Z k<Z (deepWingSuccessor I k) ∧
      Z (deepWingSuccessor I k)-Z k≤Z j-Z i := by
  classical
  let L := I.filter fun k => Z k≤Z i
  have ne : L.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,le_rfl⟩⟩
  let k := L.max' ne
  have km : k∈L := Finset.max'_mem L ne
  obtain ⟨ki,kle⟩ := Finset.mem_filter.mp km
  have ik : i≤k := Finset.le_max' L i (Finset.mem_filter.mpr ⟨hi,le_rfl⟩)
  have eql : Z k=Z i := le_antisymm kle (mono hi ki ik)
  have kj : k<j := by
    by_contra! h
    exact (not_le_of_gt lt) ((mono hj ki h).trans kle)
  have right : (I.filter fun r => k<r).Nonempty := ⟨j,Finset.mem_filter.mpr ⟨hj,kj⟩⟩
  let next := deepWingSuccessor I k
  have next_def : next=(I.filter fun r => k<r).min' right := by simp only [next,deepWingSuccessor,dite_eq_left right]
  have next_mem : next∈I.filter fun r => k<r := next_def.symm ▸ Finset.min'_mem _ right
  obtain ⟨nI,kn⟩ := Finset.mem_filter.mp next_mem
  have order : next≤j := next_def.symm ▸ Finset.min'_le _ j (Finset.mem_filter.mpr ⟨hj,kj⟩)
  have less : Z i<Z next := by
    by_contra! e
    exact kn.not_ge (Finset.le_max' L next (Finset.mem_filter.mpr ⟨nI,e⟩))
  exact ⟨k,ki,eql,eql.symm ▸ less,sub_le_sub (mono nI hj order) eql.ge⟩

end KS.Stability
