import KS.Stability.DeepWings.ActualMaturityMultiplicity
open Set
namespace KS.Stability

/-- This is exactly the original finite grid of the protected birth band.
Its count is controlled by the true spatial width and the actual step. -/
theorem actual_deep_wing_fine_grid_range {o step L R : ℝ} (sp : 0<step) (LR : L≤R) :
    let a := ⌈(L-o)/step⌉
    let b := ⌊(R-o)/step⌋
    let I := Finset.Icc a b
    (∀ i : ℤ,i∈I ↔ o+(i:ℝ)*step∈Icc L R) ∧ (I.card:ℝ)≤(R-L)/step+1 := by
  intro a b I
  have membership (i : ℤ) : i∈I ↔ o+(i:ℝ)*step∈Icc L R := by
    change i∈Finset.Icc ⌈(L-o)/step⌉ ⌊(R-o)/step⌋ ↔ _
    rw [Finset.mem_Icc,Int.ceil_le,Int.le_floor]
    constructor
    · rintro ⟨hl,hr⟩
      exact ⟨by linarith only [(div_le_iff₀ sp).mp hl],
        by linarith only [(le_div_iff₀ sp).mp hr]⟩
    · rintro ⟨hl,hr⟩
      exact ⟨(div_le_iff₀ sp).mpr (by linarith only [hl]),
        (le_div_iff₀ sp).mpr (by linarith only [hr])⟩
  refine ⟨membership,?_⟩
  by_cases ab : a≤b
  · have c : (I.card:ℤ)=b+1-a := Int.card_Icc_of_le a b (by omega)
    have cast : (I.card:ℝ)=(b:ℝ)+1-(a:ℝ) := by exact_mod_cast c
    have left := Int.le_ceil ((L-o)/step)
    have right := Int.floor_le ((R-o)/step)
    change (L-o)/step≤(a:ℝ) at left
    change (b:ℝ)≤(R-o)/step at right
    rw [←show (R-o)/step-(L-o)/step=(R-L)/step by rw [←sub_div]; congr 1; ring]
    linarith only [cast,left,right]
  · have c : I=∅ := Finset.Icc_eq_empty (by omega)
    rw [c,Finset.card_empty,Nat.cast_zero]
    exact add_nonneg (div_nonneg (sub_nonneg.mpr LR) sp.le) zero_le_one

end KS.Stability
