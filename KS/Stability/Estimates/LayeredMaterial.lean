import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace KS.Stability

/-- Two finite Cauchy–Schwarz steps retain the cubic gain from the amplitude scales. -/
theorem layeredMaterial_bounds {ι : Type*} (s : Finset ι) (θ d V : ι → ℝ) {C : ℝ}
    (hθ : ∀ j ∈ s, 0 ≤ θ j) (hV : ∀ j ∈ s, 0 ≤ V j)
    (hd : ∀ j ∈ s, |d j| ≤ C * V j) :
    let A := (∑ j ∈ s, θ j * d j) / 2
    let Dmat := ∑ j ∈ s, θ j * d j ^ 2
    let Θ := ∑ j ∈ s, θ j
    let Λ := ∑ j ∈ s, θ j * V j ^ (2 / 3 : ℝ)
    A ^ 4 ≤ C ^ 2 * Λ ^ 3 * Dmat / 16 ∧ A ^ 2 ≤ Θ * Dmat / 4 := by
  let t : ι → ℝ := fun j => |d j| ^ (1 / 3 : ℝ)
  let Q := ∑ j ∈ s, θ j * d j
  let M := ∑ j ∈ s, θ j * d j ^ 2
  let L := ∑ j ∈ s, θ j * V j ^ (2 / 3 : ℝ)
  let X := ∑ j ∈ s, θ j * t j ^ 2
  let Y := ∑ j ∈ s, θ j * t j ^ 4
  let c := |C| ^ (2 / 3 : ℝ)
  have ht₃ (j : ι) : t j ^ 3 = |d j| := by
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    norm_num
  have ht₆ (j : ι) : t j ^ 6 = d j ^ 2 := by
    calc
      t j ^ 6 = (t j ^ 3) ^ 2 := by ring
      _ = d j ^ 2 := by rw [ht₃, sq_abs]
  have hx : 0 ≤ X := Finset.sum_nonneg fun j hj => mul_nonneg (hθ j hj) (sq_nonneg _)
  have hy : 0 ≤ Y := Finset.sum_nonneg fun j hj => mul_nonneg (hθ j hj) (by positivity)
  have hm : 0 ≤ M := Finset.sum_nonneg fun j hj => mul_nonneg (hθ j hj) (sq_nonneg _)
  have hq : Q ^ 2 ≤ X * Y :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (fun j hj => mul_nonneg (hθ j hj) (sq_nonneg (t j)))
      (fun j hj => mul_nonneg (hθ j hj) (by positivity : 0 ≤ t j ^ 4))
      (fun j _ => le_of_eq (calc
        (θ j * d j) ^ 2 = θ j ^ 2 * t j ^ 6 := by rw [ht₆]; ring
        _ = (θ j * t j ^ 2) * (θ j * t j ^ 4) := by ring))
  have hy₂ : Y ^ 2 ≤ X * M :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (fun j hj => mul_nonneg (hθ j hj) (sq_nonneg (t j)))
      (fun j hj => mul_nonneg (hθ j hj) (sq_nonneg (d j)))
      (fun j _ => le_of_eq (calc
        (θ j * t j ^ 4) ^ 2 = (θ j * t j ^ 2) * (θ j * t j ^ 6) := by ring
        _ = (θ j * t j ^ 2) * (θ j * d j ^ 2) := by rw [ht₆]))
  have hxL : X ≤ c * L := by
    dsimp [X, L]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hCV := (hd j hj).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (hV j hj))
    have hpow := Real.rpow_le_rpow (abs_nonneg _) hCV (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [Real.mul_rpow (abs_nonneg _) (hV j hj)] at hpow
    have ht₂ : t j ^ 2 = |d j| ^ (2 / 3 : ℝ) := by
      dsimp [t]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      congr 1
      norm_num
    rw [ht₂, mul_left_comm c]
    exact mul_le_mul_of_nonneg_left hpow (hθ j hj)
  have hc₃ : c ^ 3 = C ^ 2 := by
    dsimp [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    have h : (2 / 3 : ℝ) * (3 : ℕ) = (2 : ℕ) := by norm_num
    rw [h, Real.rpow_natCast, sq_abs]
  have hq₄ : Q ^ 4 ≤ C ^ 2 * L ^ 3 * M := by
    calc
      Q ^ 4 = (Q ^ 2) ^ 2 := by ring
      _ ≤ (X * Y) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hq 2
      _ = X ^ 2 * Y ^ 2 := by ring
      _ ≤ X ^ 2 * (X * M) := mul_le_mul_of_nonneg_left hy₂ (sq_nonneg _)
      _ = X ^ 3 * M := by ring
      _ ≤ (c * L) ^ 3 * M := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hxL 3) hm
      _ = C ^ 2 * L ^ 3 * M := by rw [mul_pow, hc₃]
  have hq₂ : Q ^ 2 ≤ (∑ j ∈ s, θ j) * M :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s hθ
      (fun j hj => mul_nonneg (hθ j hj) (sq_nonneg (d j)))
      (fun j _ => le_of_eq (by ring))
  change (Q / 2) ^ 4 ≤ C ^ 2 * L ^ 3 * M / 16 ∧
    (Q / 2) ^ 2 ≤ (∑ j ∈ s, θ j) * M / 4
  constructor
  · rw [div_pow]
    norm_num
    exact div_le_div_of_nonneg_right hq₄ (by norm_num)
  · rw [div_pow]
    norm_num
    exact div_le_div_of_nonneg_right hq₂ (by norm_num)

/-- The mixed costs consume at most one eighth of the material dissipation.
The geometric term enters and exits with the same coefficient. -/
theorem layeredMaterial_joint_absorption {ι : Type*} (s : Finset ι) (θ d V : ι → ℝ)
    {C C₄ C₂ k G : ℝ}
    (hθ : ∀ j ∈ s, 0 ≤ θ j) (hV : ∀ j ∈ s, 0 ≤ V j)
    (hd : ∀ j ∈ s, |d j| ≤ C * V j)
    (h₄ : 0 ≤ C₄) (h₂ : 0 ≤ C₂)
    (hbudget : C₄ * C ^ 2 * (∑ j ∈ s, θ j * V j ^ (2 / 3 : ℝ)) ^ 3 +
      4 * C₂ * (∑ j ∈ s, θ j) * k ^ 2 ≤ 2) :
    let A := (∑ j ∈ s, θ j * d j) / 2
    let Dmat := ∑ j ∈ s, θ j * d j ^ 2
    (-(Dmat / 4) - G + (C₄ * A ^ 4 + C₂ * k ^ 2 * A ^ 2) ≤ -(Dmat / 8) - G) := by
  dsimp only
  obtain ⟨hA₄, hA₂⟩ := layeredMaterial_bounds s θ d V hθ hV hd
  have hM : 0 ≤ ∑ j ∈ s, θ j * d j ^ 2 :=
    Finset.sum_nonneg fun j hj => mul_nonneg (hθ j hj) (sq_nonneg _)
  nlinarith only [mul_le_mul_of_nonneg_left hA₄ h₄,
    mul_le_mul_of_nonneg_left hA₂ (mul_nonneg h₂ (sq_nonneg k)),
    mul_le_mul_of_nonneg_right hbudget hM]

end KS.Stability
