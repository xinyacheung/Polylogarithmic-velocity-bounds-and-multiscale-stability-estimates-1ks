import KS.Stability.Estimates.UnitFarClocks
open scoped BigOperators
namespace KS.Stability

/-- Three near blocks plus the single total far charge, independently
of how many physical cells there are. -/
theorem three_near_far_clocks (W N : ℝ) (hW : 24 ≤ W) (hN : 0 ≤ N) :
    let K := fun i j : ℤ => if 2 ≤ (i-j).natAbs then Real.sqrt 2*Real.exp (-W*(((i-j).natAbs:ℝ)-1)/4) else N
    (∀ i (J : Finset ℤ), ∑ j ∈ J,K i j ≤ 3*N+1) ∧ (∀ j (I : Finset ℤ), ∑ i ∈ I,K i j ≤ 3*N+1) := by
  intro K
  let F := fun i j : ℤ => if 2 ≤ (i-j).natAbs then Real.sqrt 2*Real.exp (-W*(((i-j).natAbs:ℝ)-1)/4) else 0
  let A := fun i j : ℤ => if j=i then N else 0
  have hA (i : ℤ) (J : Finset ℤ) : ∑ j ∈ J,A i j ≤ N := by
    classical
    dsimp only [A]
    simp only [Finset.sum_ite_eq']
    split_ifs <;> first | exact hN | exact le_rfl
  have HF := (unit_far_clocks W hW).1
  have hr (i : ℤ) (J : Finset ℤ) : ∑ j ∈ J,K i j ≤ 3*N+1 := by
    have H (j : ℤ) : K i j ≤ A (i-1) j+A i j+A (i+1) j+F i j := by
      by_cases hh : 2 ≤ (i-j).natAbs
      · simp only [K,F,ite_eq_left hh]; dsimp [A]; split_ifs <;> linarith
      · have he : j=i-1 ∨ j=i ∨ j=i+1 := by omega
        rcases he with he|he|he <;> subst j <;> simp only [A,F,K,ite_eq_right hh] <;> split_ifs <;> first | omega | linarith
    have h := Finset.sum_le_sum (fun j (_ : j ∈ J) => H j)
    simp only [Finset.sum_add_distrib] at h
    linarith only [h,hA (i-1) J,hA i J,hA (i+1) J,HF i J]
  refine ⟨hr,?_⟩
  intro j I
  have hsym (i : ℤ) : K i j = K j i := by
    have he : (i-j).natAbs=(j-i).natAbs := by omega
    simp only [K,he]
  exact (Finset.sum_congr rfl (fun i _ => hsym i)).le.trans (hr j I)

end KS.Stability
