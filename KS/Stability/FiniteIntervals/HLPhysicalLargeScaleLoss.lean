import KS.Stability.FiniteIntervals.HLLargeScaleLoss
open Set
namespace KS.Stability
/-- Fixed physical buffer sizes and a natural-unit deficit imply the exact
old-frame large-scale budget used in the true height oscillation. -/
theorem finite_HL_physical_large_scale_loss (V κ J A ρ D Q h x x₀ : ℝ)
    (hV : 1≤V) (hk : 0<κ) (hk₁ : κ≤1) (hJ : 0≤J) (hA : 0≤A) (hρ : 0<ρ)
    (eps : ρ^2=V^(-(2/3:ℝ))) (age : h/ρ^4=V^J) (outer : Q/ρ=V^(J-κ/4))
    (gap : ρ^2*D≤A*V^(J-κ)) (disp : ρ^3*(|x-x₀|/h)≤A*V^(-κ)) :
    ρ^3*(4*D/Q+Q/h+|x-x₀|/h)+(Real.log (Q/ρ)/Real.log 2)*((1+2*A)*ρ^2)≤
      (5*A+1+(3*J/Real.log 2)*(1+2*A))*(V^(κ/20))^(-(6/25:ℝ)) := by
  have P := finite_HL_large_scale_loss V κ J A (ρ^2*D) (ρ^3*(|x-x₀|/h)) hV hk hk₁ hJ hA gap disp
  dsimp only at P
  rw [←outer,←age,←eps] at P
  have eq : ρ^3*(4*D/Q+Q/h+|x-x₀|/h)=4*(ρ^2*D)/(Q/ρ)+(Q/ρ)/(h/ρ^4)+ρ^3*(|x-x₀|/h) := by
    have Qpos : 0<Q := by
      have u := Real.rpow_pos_of_pos (zero_lt_one.trans_le hV) (J-κ/4)
      rw [←outer] at u; exact (div_pos_iff_of_pos_right hρ).mp u
    have hp : 0<h := by
      have u := Real.rpow_pos_of_pos (zero_lt_one.trans_le hV) J
      rw [←age] at u; exact (div_pos_iff_of_pos_right (pow_pos hρ 4)).mp u
    field_simp [Qpos.ne',hp.ne',hρ.ne']
  rwa [eq]
end KS.Stability
