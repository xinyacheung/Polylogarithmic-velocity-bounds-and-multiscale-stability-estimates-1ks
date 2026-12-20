import KS.Stability.DeepWings.DeepColumnGeometricRate

namespace KS.Stability

/-- Uniform physical height increment rate after using the local
first and third jets on the same natural scale. -/
theorem protected_height_time_cost {r B : ℝ} (hr : 0 < r) (hr₂ : r^2 ≤ 1) (hB : 0 ≤ B) :
    B/r^4+B/r^6+((r^3)⁻¹)^2/2 ≤ (2*B+1/2)*((r^3)⁻¹)^2 := by
  have E : (((r^3)⁻¹)^2 : ℝ) = 1/r^6 := by field_simp [hr.ne']
  have F : B/r^4+B/r^6+(1/r^6)/2 = (B*r^2+B+1/2)/r^6 := by
    field_simp [hr.ne']
  calc
    _ = (B*r^2+B+1/2)/r^6 := by rw [E,F]
    _ ≤ (2*B+1/2)/r^6 :=
      div_le_div_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left hr₂ hB]) (by positivity)
    _ = _ := by rw [E]; ring

/-- The time and radius selected from the same depth spend half of
that receiving depth at most. -/
theorem deep_protected_window_freezing_cost {h V κ K τ R C : ℝ}
    (hh : 0 < h) (hV : 0 < V) (hC : 0 < C) (hτ : 0 ≤ τ)
    (hK : K ≤ C*V^2)
    (hAge : τ ≤ h*V^(-κ)/(8*C))
    (hRad : R ≤ h*V^(1-κ)/8) :
    2*K*τ+2*V*R ≤ h*V^(2-κ)/2 := by
  have h₁ := mul_le_mul_of_nonneg_right hK hτ
  have h₂ := mul_le_mul_of_nonneg_left hAge (mul_nonneg hC.le (sq_nonneg V))
  have h₃ := mul_le_mul_of_nonneg_left hRad hV.le
  have F : V^2*V^(-κ) = V^(2-κ) := by
    rw [← Real.rpow_natCast V 2,← Real.rpow_add hV]
    congr 1
  have J : V*V^(1-κ) = V^(2-κ) := by
    conv_lhs => lhs; rw [← Real.rpow_one V]
    rw [← Real.rpow_add hV]
    congr 1
    ring
  have h₄ : C*V^2*(h*V^(-κ)/(8*C)) = h*V^(2-κ)/8 := by
    calc
      _ = h*(V^2*V^(-κ))/8 := by field_simp [hC.ne']
      _ = _ := by rw [F]
  rw [h₄] at h₂
  have h₅ : V*(h*V^(1-κ)/8) = h*V^(2-κ)/8 := by
    calc
      _ = h*(V*V^(1-κ))/8 := by ring
      _ = _ := by rw [J]
  rw [h₅] at h₃
  linarith only [h₁,h₂,h₃]


end KS.Stability
