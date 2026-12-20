import KS.Stability.Estimates.BlockSchur
open Set
open scoped BigOperators
namespace KS.Stability
/-- Each band takes its own supremum. The upper bound must hold for every
simultaneous choice of its representatives. No compactness is needed. -/
theorem local_band_sup_bound {ι α : Type*} (s : Finset ι) (D : ι → Set α)
    (F : ι → α → ℝ) (C : ℝ) (hne : ∀ i,(D i).Nonempty)
    (h : ∀ x : ι → α,(∀ i∈s,x i∈D i) → ∑ i∈s,F i (x i)≤C) :
    ∑ i∈s,sSup (F i '' D i)≤C := by
  classical
  induction s using Finset.induction_on generalizing C with
  | empty =>
    simpa using h (fun i => (hne i).choose) (by simp)
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    have H (z : α) (hz : z∈D j) : (∑ i∈s,sSup (F i '' D i))≤C-F j z := by
      apply ih
      intro x hx
      let f := Function.update x j z
      have inside : ∀ i∈insert j s,f i∈D i := by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl|hs
        · simpa only [f,Function.update_self] using hz
        · have ne : i≠j := fun e => hj (e ▸ hs)
          simpa only [f,Function.update_of_ne ne] using hx i hs
      have test := h f inside
      rw [Finset.sum_insert hj] at test
      have eq : (∑ i∈s,F i (f i))=∑ i∈s,F i (x i) := by
        apply Finset.sum_congr rfl; intro i hi
        have ne : i≠j := fun e => hj (e ▸ hi)
        rw [show f i=x i from Function.update_of_ne ne ..]
      rw [eq,show f j=z from Function.update_self ..] at test
      linarith
    apply (le_sub_iff_add_le).mp
    apply csSup_le ((hne j).image (F j))
    rintro u ⟨z,hz,rfl⟩
    linarith only [H z hz]
end KS.Stability

