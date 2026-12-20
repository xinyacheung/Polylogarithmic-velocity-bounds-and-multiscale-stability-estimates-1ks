module

public import KS.Semigroup.H2TimeKernel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # An explicit rate absorbing the original H² time-kernel bound -/

@[expose] public section
noncomputable section
open scoped NNReal

namespace KS

/-- A growth rate depending only on the initial physical L² radius. -/
def h2GrowthRate (R : ℝ≥0) : ℝ :=
  1 + (8 * ((8 / 5 : ℝ) * smoothingConstant1) * (R : ℝ)) ^ (8 / 5 : ℝ) +
    (8 * (8 * smoothingConstant3) * (R : ℝ)) ^ (8 : ℝ)

theorem one_le_h2GrowthRate (R : ℝ≥0) : 1 ≤ h2GrowthRate R := by
  unfold h2GrowthRate
  have ha : 0 ≤ 8 * ((8 / 5 : ℝ) * smoothingConstant1) * (R : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) smoothingConstant1_pos.le)) R.property
  have hb : 0 ≤ 8 * (8 * smoothingConstant3) * (R : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) smoothingConstant3_pos.le)) R.property
  exact (le_add_of_nonneg_right (Real.rpow_nonneg ha _)).trans
    (le_add_of_nonneg_right (Real.rpow_nonneg hb _))

theorem h2GrowthRate_zero : h2GrowthRate 0 = 1 := by
  norm_num [h2GrowthRate, Real.zero_rpow]

theorem h2Growth_rpow_le_exp (x p : ℝ) (hx : 0 ≤ x) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    x ^ p ≤ Real.exp x := by
  by_cases hx₁ : x ≤ 1
  · exact (Real.rpow_le_one hx hx₁ hp₀).trans (Real.one_le_exp hx)
  · exact (Real.rpow_le_self_of_one_le (le_of_lt (lt_of_not_ge hx₁)) hp₁).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x))

theorem h2Growth_term_le (A : ℝ) (hA : 0 ≤ A) (t : ℝ≥0) (p q : ℝ)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hqp : q * p = 1) :
    A * (t : ℝ) ^ p ≤ (1 / 8 : ℝ) * Real.exp ((8 * A) ^ q * (t : ℝ)) := by
  have hbase : 0 ≤ 8 * A := mul_nonneg (by norm_num) hA
  have hscale : ((8 * A) ^ q * (t : ℝ)) ^ p = 8 * (A * (t : ℝ) ^ p) := by
    calc
      _ = ((8 * A) ^ q) ^ p * (t : ℝ) ^ p :=
        Real.mul_rpow (Real.rpow_nonneg hbase q) t.property
      _ = (8 * A) ^ (q * p) * (t : ℝ) ^ p :=
        congrArg (fun z : ℝ => z * (t : ℝ) ^ p) (Real.rpow_mul hbase q p).symm
      _ = _ := by rw [hqp, Real.rpow_one]; ring
  calc
    _ = (1 / 8 : ℝ) * (((8 * A) ^ q * (t : ℝ)) ^ p) := by rw [hscale]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (h2Growth_rpow_le_exp _ p (mul_nonneg (Real.rpow_nonneg hbase _) t.property) hp₀ hp₁)
      (by norm_num)

theorem h2Endpoint_growthFactor_le (R t : ℝ≥0) :
    Real.exp ((1 / 4 : ℝ) * (t : ℝ)) +
      h2EndpointTimeBound 0 t * (Real.exp ((1 / 4 : ℝ) * (t : ℝ))) ^ 2 * (R : ℝ) ≤
      (5 / 4 : ℝ) * Real.exp (h2GrowthRate R * (t : ℝ)) := by
  let A : ℝ := (8 / 5 : ℝ) * smoothingConstant1
  let B : ℝ := 8 * smoothingConstant3
  let a : ℝ := (8 * A * (R : ℝ)) ^ (8 / 5 : ℝ)
  let b : ℝ := (8 * B * (R : ℝ)) ^ (8 : ℝ)
  let P : ℝ := A * (t : ℝ) ^ (5 / 8 : ℝ) + B * (t : ℝ) ^ (1 / 8 : ℝ)
  have hA : 0 ≤ A := mul_nonneg (by norm_num) smoothingConstant1_pos.le
  have hB : 0 ≤ B := mul_nonneg (by norm_num) smoothingConstant3_pos.le
  have ha : 0 ≤ a :=
    Real.rpow_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA) R.property) _
  have hb : 0 ≤ b :=
    Real.rpow_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB) R.property) _
  have h₁ : A * (R : ℝ) * (t : ℝ) ^ (5 / 8 : ℝ) ≤
      (1 / 8 : ℝ) * Real.exp (a * (t : ℝ)) := by
    simpa only [a, mul_assoc] using
      h2Growth_term_le (A * (R : ℝ)) (mul_nonneg hA R.property) t (5 / 8) (8 / 5)
        (by norm_num) (by norm_num) (by norm_num)
  have h₂ : B * (R : ℝ) * (t : ℝ) ^ (1 / 8 : ℝ) ≤
      (1 / 8 : ℝ) * Real.exp (b * (t : ℝ)) := by
    simpa only [b, mul_assoc] using
      h2Growth_term_le (B * (R : ℝ)) (mul_nonneg hB R.property) t (1 / 8) 8
        (by norm_num) (by norm_num) (by norm_num)
  have hexp₀ := Real.one_le_exp (mul_nonneg (add_nonneg ha hb) t.property)
  have hexp₁ : Real.exp (a * (t : ℝ)) ≤ Real.exp ((a + b) * (t : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) t.property)
  have hexp₂ : Real.exp (b * (t : ℝ)) ≤ Real.exp ((a + b) * (t : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha) t.property)
  have hP : 1 + P * (R : ℝ) ≤ (5 / 4 : ℝ) * Real.exp ((a + b) * (t : ℝ)) := by
    calc
      _ = 1 + A * (R : ℝ) * (t : ℝ) ^ (5 / 8 : ℝ) +
          B * (R : ℝ) * (t : ℝ) ^ (1 / 8 : ℝ) := by dsimp [P]; ring
      _ ≤ 1 + (1 / 8 : ℝ) * Real.exp (a * (t : ℝ)) +
          (1 / 8 : ℝ) * Real.exp (b * (t : ℝ)) := add_le_add (add_le_add le_rfl h₁) h₂
      _ ≤ Real.exp ((a + b) * (t : ℝ)) + (1 / 8 : ℝ) * Real.exp ((a + b) * (t : ℝ)) +
          (1 / 8 : ℝ) * Real.exp ((a + b) * (t : ℝ)) :=
        add_le_add (add_le_add hexp₀ (mul_le_mul_of_nonneg_left hexp₁ (by norm_num)))
          (mul_le_mul_of_nonneg_left hexp₂ (by norm_num))
      _ = _ := by ring
  have he : (Real.exp ((1 / 4 : ℝ) * (t : ℝ))) ^ 2 = Real.exp ((1 / 2 : ℝ) * (t : ℝ)) := by
    rw [pow_two, ← Real.exp_add,
      show (1 / 4 : ℝ) * (t : ℝ) + (1 / 4 : ℝ) * (t : ℝ) = (1 / 2 : ℝ) * (t : ℝ) by ring]
  have hkernel : h2EndpointTimeBound 0 t * (Real.exp ((1 / 4 : ℝ) * (t : ℝ))) ^ 2 * (R : ℝ) =
      Real.exp (t : ℝ) * (P * (R : ℝ)) := by
    have hη : duhamelExponent 0 = (1 / 2 : ℝ) := by norm_num [duhamelExponent]
    rw [h2EndpointTimeBound, hη, he]
    change (Real.exp ((1 / 2 : ℝ) * (t : ℝ)) * P) * Real.exp ((1 / 2 : ℝ) * (t : ℝ)) * (R : ℝ) = _
    calc
      _ = (Real.exp ((1 / 2 : ℝ) * (t : ℝ)) * Real.exp ((1 / 2 : ℝ) * (t : ℝ))) *
          (P * (R : ℝ)) := by ring
      _ = _ := by
        rw [← Real.exp_add,
          show (1 / 2 : ℝ) * (t : ℝ) + (1 / 2 : ℝ) * (t : ℝ) = (t : ℝ) by ring]
  have hlinear : Real.exp ((1 / 4 : ℝ) * (t : ℝ)) ≤ Real.exp (t : ℝ) := by
    have h : (1 / 4 : ℝ) * (t : ℝ) ≤ 1 * (t : ℝ) :=
      mul_le_mul_of_nonneg_right (by norm_num) t.property
    exact Real.exp_le_exp.mpr (h.trans_eq (one_mul _))
  calc
    _ ≤ Real.exp (t : ℝ) + h2EndpointTimeBound 0 t *
        (Real.exp ((1 / 4 : ℝ) * (t : ℝ))) ^ 2 * (R : ℝ) := add_le_add hlinear le_rfl
    _ = Real.exp (t : ℝ) * (1 + P * (R : ℝ)) := by rw [hkernel]; ring
    _ ≤ Real.exp (t : ℝ) * ((5 / 4 : ℝ) * Real.exp ((a + b) * (t : ℝ))) :=
      mul_le_mul_of_nonneg_left hP (Real.exp_nonneg _)
    _ = _ := by
      change _ = (5 / 4 : ℝ) * Real.exp ((1 + a + b) * (t : ℝ))
      rw [show (1 + a + b) * (t : ℝ) = (t : ℝ) + (a + b) * (t : ℝ) by ring, Real.exp_add]
      ring

end KS
