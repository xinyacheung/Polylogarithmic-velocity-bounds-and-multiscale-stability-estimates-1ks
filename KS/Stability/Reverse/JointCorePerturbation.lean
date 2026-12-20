import KS.Stability.Reverse.JointIMSSquares
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

private theorem abs_cross (ε : ℝ) (hp : 0<ε) (x y : ℝ) :
    2*|x*y|≤ε*x^2+ε⁻¹*y^2 := by
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [mul_add,←mul_assoc ε ε⁻¹,mul_inv_cancel₀ hp.ne',one_mul]
  rw [abs_mul,←sq_abs x,←sq_abs y]
  nlinarith only [sq_nonneg (ε*|x| - |y|)]

/-- Joint high-core comparison with the actual base squares, both cross
terms and the lower-order mixed sign charged exactly once. -/
theorem reverse_joint_core_perturbation (ε : ℝ) (hp : 0<ε)
    (a A da dA q Y D Z : ℝ) :
    let L := Z+a^2*Y
    let P := 2*a*D+da*Y
    jointSpatialDensity (a+A) (da+dA) q Y D Z ≤
      jointSpatialDensity a da q Y D Z+ε*(L^2+P^2)+
      (1+ε⁻¹)*(8*a^2*A^2*Y^2+2*A^4*Y^2+8*A^2*D^2+2*dA^2*Y^2)+2*|a*A| *Y^2 := by
  intro L P
  let m := (2*a*A+A^2)*Y
  let n := 2*A*D+dA*Y
  have E : jointSpatialDensity (a+A) (da+dA) q Y D Z=
      jointSpatialDensity a da q Y D Z-2*(L*m)-m^2+2*(P*n)+n^2-(2*a*A+A^2)*Y^2 := by
    dsimp only [L,P,m,n,jointSpatialDensity]
    ring
  have hL : -2*(L*m)≤ε*L^2+ε⁻¹*m^2 := by linarith only [abs_cross ε hp L m,neg_abs_le (L*m)]
  have hP : 2*(P*n)≤ε*P^2+ε⁻¹*n^2 := by linarith only [abs_cross ε hp P n,le_abs_self (P*n)]
  have low := mul_le_mul_of_nonneg_right (neg_abs_le (a*A)) (sq_nonneg Y)
  have m₂ : m^2≤8*a^2*A^2*Y^2+2*A^4*Y^2 := by
    dsimp only [m]
    nlinarith only [sq_nonneg (2*a*A*Y-A^2*Y)]
  have n₂ : n^2≤8*A^2*D^2+2*dA^2*Y^2 := by
    dsimp only [n]
    nlinarith only [sq_nonneg (2*A*D-dA*Y)]
  have b := mul_le_mul_of_nonneg_left (add_le_add m₂ n₂) (show 0≤1+ε⁻¹ by positivity)
  have low₀ := mul_nonneg (sq_nonneg A) (sq_nonneg Y)
  rw [E]
  linarith only [hL,hP,b,low,low₀,sq_nonneg m]
end KS.Stability
