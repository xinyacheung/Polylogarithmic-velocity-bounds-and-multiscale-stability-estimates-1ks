import KS.Stability.FiniteIntervals.HLCommonBirthComparison
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability
/-- Moving from a short interval to its doubled interval uses half of
the adjacent slope jump at that scale. The terminal locations stay fixed. -/
theorem finite_HL_adjacent_doubling (F : ℝ → ℝ) (x r : ℝ) (hr : 0<r)
    (n : ℕ) (E : ℕ → ℝ) :
    let q := fun i : ℕ => (2:ℝ)^i*r
    let L := fun i : ℕ => (F (x+q i)-F x)/q i
    let R := fun i : ℕ => (F (x+r)-F (x+r-q i))/q i
    (∀ i<n,(F (x+2*q i)-F (x+q i))/q i-L i≤E i) →
    (∀ i<n,R i-(F (x+r-q i)-F (x+r-2*q i))/q i≤E i) →
    L n-(∑ i∈Finset.range n,E i)/2≤(F (x+r)-F x)/r ∧
    (F (x+r)-F x)/r≤R n+(∑ i∈Finset.range n,E i)/2 := by
  intro q L R hl hr'
  have qp (i : ℕ) : 0<q i := by dsimp [q]; positivity
  have dbl (i : ℕ) : q (i+1)=2*q i := by dsimp [q]; rw [pow_succ]; ring
  have ld (i : ℕ) (hi : i<n) : L (i+1)≤L i+E i/2 := by
    have H := hl i hi
    have id : L (i+1)=(L i+(F (x+2*q i)-F (x+q i))/q i)/2 := by
      dsimp only [L]; rw [dbl]; field_simp [(qp i).ne']; ring
    rw [id]; linarith only [H]
  have rd (i : ℕ) (hi : i<n) : R i≤R (i+1)+E i/2 := by
    have H := hr' i hi
    have id : R (i+1)=(R i+(F (x+r-q i)-F (x+r-2*q i))/q i)/2 := by
      dsimp only [R]; rw [dbl]; field_simp [(qp i).ne']; ring
    rw [id]; linarith only [H]
  have all (m : ℕ) (hm : m≤n) :
      L m≤L 0+(∑ i∈Finset.range m,E i)/2 ∧ R 0≤R m+(∑ i∈Finset.range m,E i)/2 := by
    induction m with
    | zero => simp
    | succ i ih =>
      obtain ⟨le,re⟩ := ih (Nat.le_of_succ_le hm)
      rw [Finset.sum_range_succ]
      exact ⟨by linarith only [le,ld i hm],by linarith only [re,rd i hm]⟩
  have initL : L 0=(F (x+r)-F x)/r := by simp [L,q]
  have initR : R 0=(F (x+r)-F x)/r := by simp [R,q]
  obtain ⟨low,high⟩ := all n le_rfl
  rw [initL] at low
  rw [initR] at high
  exact ⟨by linarith only [low],high⟩
end KS.Stability