module

public import KS.Semigroup.L1Endpoints

/-!
# Actual spatial products consumed by the first smoothing endpoint

The product is Mathlib's Hölder bilinear map on actual Lp equivalence classes.
The estimates below concern fixed positive time; no time integral or solution
trajectory is constructed here.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped NNReal ENNReal

namespace KS

def productL1 : L2 →L[ℂ] L2 →L[ℂ] L1 :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume 2 2 1

theorem coeFn_productL1 (u v : L2) :
    productL1 u v =ᵐ[volume] fun x => u x * v x :=
  (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 1) u v

theorem norm_productL1_le (u v : L2) : ‖productL1 u v‖ ≤ ‖u‖ * ‖v‖ := by
  exact ((ContinuousLinearMap.mul ℂ ℂ).norm_holder_apply_apply_le (r := 1) u v).trans
    (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_mul_le ℂ ℂ)
        (norm_nonneg u)).trans_eq (one_mul ‖u‖)) (norm_nonneg v))

theorem productL1_square_sub (u v : L2) :
    productL1 u u - productL1 v v = productL1 (u - v) u + productL1 v (u - v) := by
  simp only [map_sub, sub_apply, sub_add_sub_cancel]

theorem norm_productL1_square_sub_le (u v : L2) :
    ‖productL1 u u - productL1 v v‖ ≤ (‖u‖ + ‖v‖) * ‖u - v‖ := by
  rw [productL1_square_sub]
  simpa only [add_mul, mul_comm] using
    (norm_add_le (productL1 (u - v) u) (productL1 v (u - v))).trans
      (add_le_add (norm_productL1_le (u - v) u) (norm_productL1_le v (u - v)))

/-- The actual bilinear spatial term, with the endpoint applied to the Hölder product. -/
def smoothingProduct (η : ℝ) (t : ℝ≥0) (ht : 0 < t) : L2 →L[ℂ] L2 →L[ℂ] L2 :=
  (endpoint1 η t ht).postcomp L2 ∘L productL1

theorem smoothingProduct_apply (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (u v : L2) :
    smoothingProduct η t ht u v = endpoint1 η t ht (productL1 u v) := rfl

theorem norm_endpoint1_productL1_le (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (u v : L2) :
    ‖endpoint1 η t ht (productL1 u v)‖ ≤ smoothingConstant1 *
      Real.exp ((1 / 2 - η) * (t : ℝ)) * (t : ℝ) ^ (-(3 / 8 : ℝ)) * ‖u‖ * ‖v‖ := by
  simpa only [mul_assoc] using (norm_endpoint1_apply_le η t ht (productL1 u v)).trans
    (mul_le_mul_of_nonneg_left (norm_productL1_le u v)
      (mul_nonneg (mul_nonneg smoothingConstant1_pos.le (Real.exp_nonneg _))
        (Real.rpow_nonneg (x := (t : ℝ)) t.property _)))

theorem norm_smoothingProduct_le (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (u v : L2) :
    ‖smoothingProduct η t ht u v‖ ≤ smoothingConstant1 *
      Real.exp ((1 / 2 - η) * (t : ℝ)) * (t : ℝ) ^ (-(3 / 8 : ℝ)) * ‖u‖ * ‖v‖ :=
  norm_endpoint1_productL1_le η t ht u v

theorem norm_endpoint1_square_sub_le (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (u v : L2) :
    ‖endpoint1 η t ht (productL1 u u - productL1 v v)‖ ≤ smoothingConstant1 *
      Real.exp ((1 / 2 - η) * (t : ℝ)) * (t : ℝ) ^ (-(3 / 8 : ℝ)) *
        (‖u‖ + ‖v‖) * ‖u - v‖ := by
  simpa only [mul_assoc] using
    (norm_endpoint1_apply_le η t ht (productL1 u u - productL1 v v)).trans
      (mul_le_mul_of_nonneg_left (norm_productL1_square_sub_le u v)
        (mul_nonneg (mul_nonneg smoothingConstant1_pos.le (Real.exp_nonneg _))
          (Real.rpow_nonneg (x := (t : ℝ)) t.property _)))

theorem norm_smoothingProduct_square_sub_le (η : ℝ) (t : ℝ≥0) (ht : 0 < t) (u v : L2) :
    ‖smoothingProduct η t ht u u - smoothingProduct η t ht v v‖ ≤ smoothingConstant1 *
      Real.exp ((1 / 2 - η) * (t : ℝ)) * (t : ℝ) ^ (-(3 / 8 : ℝ)) *
        (‖u‖ + ‖v‖) * ‖u - v‖ := by
  simpa only [smoothingProduct_apply, map_sub] using norm_endpoint1_square_sub_le η t ht u v

end KS
