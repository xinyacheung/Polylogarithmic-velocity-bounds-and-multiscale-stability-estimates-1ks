import KS.Stability.Estimates.ShellTimeCauchy
open Real
namespace KS.Stability
/-- Combines the two separate physical graph estimates, charging the
larger local rate only once in the endpoint pairing. -/
theorem shell_graph_product (A B F G u v C δ : ℝ)
    (hF : 0≤F) (hG : 0≤G) (hC : 0≤C) (hUV : u≤v)
    (hA : A≤39*F^2*Real.exp u) (hB : B≤156*G^2*Real.exp v) :
    C*Real.exp (-δ)*Real.sqrt A*Real.sqrt B ≤
      78*C*Real.exp (v-δ)*F*G := by
  have ha := Real.sqrt_le_sqrt (hA.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hUV) (by positivity)))
  have hb := Real.sqrt_le_sqrt hB
  have h := mul_le_mul ha hb (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_mul (by positivity : 0≤39*F^2*Real.exp v)] at h
  have he : 39*F^2*Real.exp v*(156*G^2*Real.exp v)=(78*F*G*Real.exp v)^2 := by ring
  rw [he, Real.sqrt_sq (by positivity)] at h
  have H := mul_le_mul_of_nonneg_left h (show 0≤C*Real.exp (-δ) by positivity)
  rw [sub_eq_add_neg,Real.exp_add]
  linarith only [H]
end KS.Stability