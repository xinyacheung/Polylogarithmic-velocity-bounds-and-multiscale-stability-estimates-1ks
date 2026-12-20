import KS.Stability.PhysicalSpace.LayerSpatialConjugation
import KS.Stability.PhysicalSpace.LinearizedHeightEnergyRectangleTime

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators

namespace KS.Stability

/-- Pair the fourth-order generator and the actual drift in space, for
one weight, one material potential and one residual. -/
theorem weak_joint_weight_cutoff_spatial_pairing (b U W S M : ℝ → ℝ)
    {K : ℝ≥0} (hb : Differentiable ℝ b) (hA : LipschitzWith K (deriv b))
    (hU : ContDiff ℝ 1 U) (hW : ContDiff ℝ 4 W)
    (l r : ℝ) (hl : W l = 0) (hr : W r = 0)
    (hdl : deriv W l = 0) (hdr : deriv W r = 0)
    (hS : IntervalIntegrable S volume l r) (hM : IntervalIntegrable M volume l r) :
    let A := deriv b
    let Y := fun x => Real.exp (-b x)*W x
    let Q := fun x => Real.exp (-b x)*Y x
    let L := fun x => -iteratedDeriv 4 W x-iteratedDeriv 2 W x
    let R := fun x => S x-(L x-U x*deriv W x)
    (∫ x in l..r, Q x*S x+(U x*A x-M x)*(Y x)^2) =
      (∫ x in l..r, -(deriv (deriv Y) x+(A x)^2*Y x)^2 +
        (2*A x*deriv Y x+deriv A x*Y x)^2+(deriv Y x)^2-(A x*Y x)^2) +
      (∫ x in l..r, (deriv U x/2-M x)*(Y x)^2) + ∫ x in l..r, Q x*R x := by
  dsimp only
  let A := deriv b
  let Y := fun x => Real.exp (-b x)*W x
  let Q := fun x => Real.exp (-b x)*Y x
  let L := fun x => -iteratedDeriv 4 W x-iteratedDeriv 2 W x
  let R := fun x => S x-(L x-U x*deriv W x)
  let N := fun x => L x*Q x
  let J := fun x => (-U x*deriv W x)*Q x
  let D := fun x => (U x*A x-M x)*(Y x)^2
  let C := fun x => (deriv U x/2-U x*A x)*(Y x)^2
  let H := fun x => (deriv U x/2-M x)*(Y x)^2
  let V := fun x => Q x*R x
  have hW₁ : ContDiff ℝ 1 W := hW.of_le (by norm_num)
  have he : Continuous (fun x => Real.exp (-b x)) := Real.continuous_exp.comp hb.continuous.neg
  have hY : Continuous Y := he.mul hW.continuous
  have hQ : Continuous Q := he.mul hY
  have hL : Continuous L := (hW.continuous_iteratedDeriv 4 (by norm_num)).neg.sub
    (hW.continuous_iteratedDeriv 2 (by norm_num))
  have hUw : Continuous (fun x => U x*deriv W x) :=
    hU.continuous.mul (hW₁.continuous_deriv (by norm_num))
  have hN : IntervalIntegrable N volume l r := (hL.mul hQ).intervalIntegrable _ _
  have hJ : IntervalIntegrable J volume l r := ((hU.continuous.neg.mul (hW₁.continuous_deriv (by norm_num))).mul hQ).intervalIntegrable _ _
  have hD : IntervalIntegrable D volume l r :=
    (((hU.continuous.mul hA.continuous).intervalIntegrable _ _).sub hM).mul_continuousOn (hY.pow 2).continuousOn
  have hC : IntervalIntegrable C volume l r :=
    ((((hU.continuous_deriv (by norm_num)).div_const 2).sub (hU.continuous.mul hA.continuous)).mul
      (hY.pow 2)).intervalIntegrable _ _
  have hV : IntervalIntegrable V volume l r := (hS.sub ((hL.sub hUw).intervalIntegrable _ _)).continuousOn_mul hQ.continuousOn
  have hsplit : (∫ x in l..r, Q x*S x+(U x*A x-M x)*(Y x)^2) =
      (∫ x in l..r, N x)+(∫ x in l..r, J x)+(∫ x in l..r, D x)+∫ x in l..r, V x := by
    have HH : (∫ x in l..r, Q x*S x+(U x*A x-M x)*(Y x)^2) =
        ∫ x in l..r, N x+J x+D x+V x := by
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only [N,J,D,V,R]
      ring
    rw [HH,intervalIntegral.integral_add ((hN.add hJ).add hD) hV,
      intervalIntegral.integral_add (hN.add hJ) hD,intervalIntegral.integral_add hN hJ]
  have hHD : (∫ x in l..r, C x)+(∫ x in l..r, D x) = ∫ x in l..r, H x := by
    rw [← intervalIntegral.integral_add hC hD]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only [C,D,H]
    ring
  have hTrans := weak_conjugation_transport_integral hb hA hW₁ hU l r hl hr
  have hSp := weak_conjugation_spatial_integral hb hA hW l r hl hr hdl hdr
  have hSp' : (∫ x in l..r, N x) = ∫ x in l..r,
      -(deriv (deriv Y) x+(A x)^2*Y x)^2 +
        (2*A x*deriv Y x+deriv A x*Y x)^2+(deriv Y x)^2-(A x*Y x)^2 := by
    simpa only [N,L,iteratedDeriv_succ,iteratedDeriv_zero] using hSp
  change (∫ x in l..r, Q x*S x+(U x*A x-M x)*(Y x)^2) = _+(∫ x in l..r, H x)+∫ x in l..r, V x
  change (∫ x in l..r, J x) = ∫ x in l..r, C x at hTrans
  rw [hsplit,hTrans,hSp', ← hHD]
  ring


end KS.Stability