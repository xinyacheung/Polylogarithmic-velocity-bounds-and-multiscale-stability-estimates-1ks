import KS.Stability.PhysicalSpace.ActualMotherFarCells
import KS.Stability.Estimates.BlockSchur

open Set Filter MeasureTheory
open scoped BigOperators NNReal InnerProduct Function
namespace KS.Stability

theorem cell_block_pair_self (I : Set ℝ) (hi : MeasurableSet I) (p : CellL2) :
    inner ℝ (cellBlock I hi p) p=‖cellBlock I hi p‖^2 := by
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cell_block_ae I hi p] with x hx
  by_cases h : x∈I
  · simp only [hx,Set.indicator_of_mem h]
  · simp only [hx,Set.indicator_of_notMem h,inner_zero_left,inner_zero_right]

theorem cell_block_finset_sum {ι : Type*} (I : Set ℝ) (hi : MeasurableSet I)
    (J : Finset ι) (u : ι → CellL2) :
    cellBlock I hi (∑ j∈J,u j)=∑ j∈J,cellBlock I hi (u j) := by
  apply Lp.ext
  have ha : ∀ᵐ x ∂cellMeasure,∀ j∈J,
      cellBlock I hi (u j) x=I.indicator (u j : ℝ → ℝ) x := by
    exact (ae_ball_iff J.finite_toSet.countable).mpr (fun j _ => cell_block_ae I hi (u j))
  filter_upwards [cell_block_ae I hi (∑ j∈J,u j),Lp.coeFn_finsetSum J u,
    Lp.coeFn_finsetSum J (fun j => cellBlock I hi (u j)),ha] with x h1 h2 h3 h4
  simp only [h1,h3,Finset.sum_apply]
  by_cases hx : x∈I
  · rw [Set.indicator_of_mem hx,h2]
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl (fun j hj => by rw [h4 j hj,Set.indicator_of_mem hx])
  · rw [Set.indicator_of_notMem hx]
    symm
    exact Finset.sum_eq_zero (fun j hj => by rw [h4 j hj,Set.indicator_of_notMem hx])

/-- Exact finite partition in the actual mother measure. There is no
unproved interchange of an infinite spatial sum with the evolution. -/
theorem cell_finite_partition (J : Finset ℤ) (S : ℤ → Set ℝ)
    (hm : ∀ j,MeasurableSet (S j)) (hd : Pairwise (Disjoint on S))
    (hc : ∀ᵐ x ∂cellMeasure,∃ j∈J,x∈S j) (p : CellL2) :
    (∑ j∈J,cellBlock (S j) (hm j) p)=p ∧
      (∑ j∈J,‖cellBlock (S j) (hm j) p‖^2)=‖p‖^2 := by
  classical
  let u := fun j => cellBlock (S j) (hm j) p
  have HP : (∑ j∈J,u j)=p := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_finsetSum J u,ae_all_iff.mpr (fun j => cell_block_ae (S j) (hm j) p),hc]
      with x hx hu hh
    obtain ⟨j,hj,hxj⟩ := hh
    simp only [hx,Finset.sum_apply]
    rw [Finset.sum_eq_single_of_mem j hj]
    · exact (hu j).trans (Set.indicator_of_mem hxj _)
    · intro i _ hij
      exact (hu i).trans (Set.indicator_of_notMem (fun hi => Set.disjoint_left.mp (hd hij) hi hxj) _)
  refine ⟨HP,?_⟩
  calc
    _ = ∑ j∈J,inner ℝ (u j) p :=
      Finset.sum_congr rfl (fun j _ => (cell_block_pair_self (S j) (hm j) p).symm)
    _ = inner ℝ (∑ j∈J,u j) p := (sum_inner ..).symm
    _ = _ := by rw [HP,real_inner_self_eq_norm_sq]

theorem mother_grid_finite_partition (left d o L : ℝ) (hd : 0<d) (hL : 0<L) :
    let S := motherGridCell left d o L
    let J := Finset.Icc ⌊(left-o)/L⌋ ⌊(left+d-o)/L⌋
    Pairwise (Disjoint on S) ∧ (∀ᵐ x ∂cellMeasure,∃ j∈J,x∈S j) := by
  intro S J
  have he (j : ℤ) (x : ℝ) : x∈S j ↔ ⌊(left+d*x-o)/L⌋=j := by
    rw [Int.floor_eq_iff,le_div_iff₀ hL,div_lt_iff₀ hL]
    change _≤left+d*x ∧ left+d*x<_ ↔ _
    constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith
  constructor
  · intro i j hij
    exact Set.disjoint_left.mpr (fun x hi hj => hij (((he i x).mp hi).symm.trans ((he j x).mp hj)))
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with x hx
    refine ⟨⌊(left+d*x-o)/L⌋,?_,(he _ x).mpr rfl⟩
    apply Finset.mem_Icc.mpr
    constructor
    · apply Int.floor_mono
      apply div_le_div_of_nonneg_right _ hL.le
      nlinarith only [mul_nonneg hd.le hx.1.le]
    · apply Int.floor_mono
      apply div_le_div_of_nonneg_right _ hL.le
      nlinarith only [mul_le_mul_of_nonneg_left hx.2 hd.le]

end KS.Stability
