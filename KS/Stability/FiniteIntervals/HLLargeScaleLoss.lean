import KS.Stability.FiniteIntervals.HLPhysicalShallowQuarter
open Set
namespace KS.Stability
/-- Fixed old-amplitude exponents pay the terminal support and the
per-scale anti-diffusive cost uniformly. The large-age exponent does not
vary with V. Input lengths and heights are in old natural units. -/
theorem finite_HL_large_scale_loss (V κ J A U X : ℝ) (hV : 1≤V)
    (hk : 0<κ) (hk₁ : κ≤1) (hJ : 0≤J) (hA : 0≤A)
    (hU : U≤A*V^(J-κ)) (hX : X≤A*V^(-κ)) :
    let Q := V^(J-κ/4)
    let L := V^(κ/20)
    let ε := V^(-(2/3:ℝ))
    4*U/Q+Q/V^J+X+(Real.log Q/Real.log 2)*((1+2*A)*ε) ≤
      (5*A+1+(3*J/Real.log 2)*(1+2*A))*L^(-(6/25:ℝ)) := by
  intro Q L ε
  have vp := zero_lt_one.trans_le hV
  have Qp : 0<Q := Real.rpow_pos_of_pos vp _
  let target := -(3*κ/250)
  have f : L^(-(6/25:ℝ))=V^target := by
    dsimp [L,target]; rw [←Real.rpow_mul vp.le]; congr 1; ring
  have rat : V^(J-κ)/Q=V^(-(3*κ/4)) := by
    dsimp [Q]; rw [←Real.rpow_sub vp]; congr 1; ring
  have rat' : Q/V^J=V^(-(κ/4)) := by
    dsimp [Q]; rw [←Real.rpow_sub vp]; congr 1; ring
  have low := div_le_div_of_nonneg_right hU Qp.le
  rw [mul_div_assoc,rat] at low
  have comp (w : ℝ) (hw : w≤target) : V^w≤V^target := Real.rpow_le_rpow_of_exponent_le hV hw
  have a1 := mul_le_mul_of_nonneg_left (comp (-(3*κ/4)) (by dsimp [target]; linarith)) hA
  have a2 := comp (-(κ/4)) (by dsimp [target]; linarith)
  have a3 := mul_le_mul_of_nonneg_left (comp (-κ) (by dsimp [target]; linarith)) hA
  have ln : Real.log Q≤J*Real.log V := by
    dsimp [Q]; rw [Real.log_rpow vp]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg hV)
  have lg := Real.log_le_rpow_div vp.le (show (0:ℝ)<1/3 by norm_num)
  have lnum : Real.log V≤3*V^(1/3:ℝ) := by linarith only [lg]
  have pc := mul_le_mul_of_nonneg_left lnum hJ
  have denom := Real.log_pos (by norm_num : (1:ℝ)<2)
  have bound := div_le_div_of_nonneg_right (ln.trans pc) denom.le
  have coef : 0≤(1+2*A)*ε := by dsimp [ε]; positivity
  have anti := mul_le_mul_of_nonneg_right bound coef
  have join : V^(1/3:ℝ)*ε=V^(-(1/3:ℝ)) := by
    dsimp [ε]; rw [←Real.rpow_add vp]; norm_num
  have re : J*(3*V^(1/3:ℝ))/Real.log 2*((1+2*A)*ε)=
      (3*J/Real.log 2)*(1+2*A)*V^(-(1/3:ℝ)) := by rw [←join]; ring
  rw [re] at anti
  have coeff : 0≤(3*J/Real.log 2)*(1+2*A) := by positivity
  have endrate := mul_le_mul_of_nonneg_left (comp (-(1/3:ℝ)) (by dsimp [target]; linarith only [hk₁])) coeff
  have pull : 4*U/Q=4*(U/Q) := by ring
  rw [f,pull,rat']
  linarith only [low,a1,a2,hX,a3,anti,endrate]
end KS.Stability
