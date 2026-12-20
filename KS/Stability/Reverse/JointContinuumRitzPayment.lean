import KS.Stability.Reverse.JointSchurFreeMargin
open Set MeasureTheory
namespace KS.Stability

/-- On one half-line sector, use the lower step multiplier on both orthogonal
blocks. The finite Ritz error applies to the projected block only and the
coefficient and physical-tail error applies once to the whole test. -/
theorem reverse_joint_continuum_ritz_payment
    (p h W Y F H X total μ ρ η δ ξ κ τ : ℝ)
    (floorP : μ*p^2≤W) (floorH : μ*h^2≤Y) (ritz : ρ≤1)
    (finite : -(ρ*W+η*p^2)≤F) (complement : -(κ*h^2)≤H)
    (cross : -(ξ*p*h)≤X)
    (error : W+Y+F+H+2*X-δ*(p^2+h^2)≤total)
    (affine : ℝ) (cost : ℝ)
    (schur : total+affine≤cost)
    (pMargin : τ≤μ*(1-ρ)-η-δ-4*ξ^2)
    (hMargin : τ≤μ-κ-δ-1/4) :
    τ*(p^2+h^2)+affine≤cost := by
  have Pw := mul_le_mul_of_nonneg_left floorP (sub_nonneg.mpr ritz)
  have mp := mul_le_mul_of_nonneg_right pMargin (sq_nonneg p)
  have mh := mul_le_mul_of_nonneg_right hMargin (sq_nonneg h)
  nlinarith only [Pw, floorH, finite, complement, cross, error, schur,
    mp, mh, sq_nonneg (2*ξ*p-h/2)]

/-- The conservative decimal bounds in the stored certificate suffice for
the published 0.03 margin if the raw matrix calculation meets η ≤ 0.0001. -/
theorem reverse_joint_ritz_numerical_budget {ρ δ ξ κ η : ℝ}
    (ritz : ρ≤0.939368) (raw : δ≤0.005333) (e0 : 0≤ξ)
    (ec : ξ≤0.005547) (cc : κ≤0.1) (num : η≤0.0001) :
    (0.03:ℝ)≤0.62*(1-ρ)-η-δ-4*ξ^2 ∧ (0.03:ℝ)≤0.62-κ-δ-1/4 := by
  have s := mul_nonneg (sub_nonneg.mpr ec) (show 0≤0.005547+ξ by linarith)
  constructor <;> nlinarith

end KS.Stability
