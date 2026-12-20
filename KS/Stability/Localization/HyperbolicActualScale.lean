import KS.Stability.FiniteIntervals.HLFirstUnitScales
namespace KS.Stability
/-- The receiving hyperbolic field is an existing true slow solution with
new spatial parameter ρ B^(1/6) and slow length B^(5/6). -/
theorem local_hyperbolic_actual_scale {ρ B : ℝ} (bp : 0<B) :
    let r := ρ*B^(1/6:ℝ)
    let L := B^(5/6:ℝ)
    r^3=ρ^3*B^(1/2:ℝ) ∧ r*L=ρ*B ∧ r^4*L=ρ^4*B^(3/2:ℝ) ∧
      (L^3)⁻¹=B^(-(5/2:ℝ)) ∧ r^2/L=ρ^2*B^(-(1/2:ℝ)) ∧ (r^2/L)^2/((L^3)⁻¹)=(ρ^2*B^(3/4:ℝ))^2 := by
  intro r L
  have pow (x : ℝ) (n : ℕ) : (B^x)^n=B^(x*n) := by
    rw [←Real.rpow_natCast (B^x) n,←Real.rpow_mul bp.le]
  have add (x y : ℝ) : B^x*B^y=B^(x+y) := (Real.rpow_add bp x y).symm
  have inv (x : ℝ) : (B^x)⁻¹=B^(-x) := (Real.rpow_neg bp.le x).symm
  have three : r^3=ρ^3*B^(1/2:ℝ) := by dsimp [r]; rw [mul_pow,pow]; norm_num
  have one : r*L=ρ*B := by dsimp [r,L]; rw [mul_assoc,add]; norm_num
  have four : r^4*L=ρ^4*B^(3/2:ℝ) := by dsimp [r,L]; rw [mul_pow,pow,mul_assoc,add]; norm_num
  have nu : (L^3)⁻¹=B^(-(5/2:ℝ)) := by dsimp [L]; rw [pow,inv]; norm_num
  have eta : r^2/L=ρ^2*B^(-(1/2:ℝ)) := by dsimp [r,L]; rw [div_eq_mul_inv,mul_pow,pow,inv,mul_assoc,add]; norm_num
  refine ⟨three,one,four,nu,eta,?_⟩
  rw [eta,nu,div_eq_mul_inv,mul_pow,mul_pow,pow,pow,inv,mul_assoc,add]
  norm_num
end KS.Stability