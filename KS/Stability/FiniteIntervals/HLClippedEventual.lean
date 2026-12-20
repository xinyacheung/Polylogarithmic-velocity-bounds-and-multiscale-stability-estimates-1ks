import KS.Stability.FiniteIntervals.HLFirstUnitCollarPrice
open Set Filter
namespace KS.Stability
/-- Fixed old envelope exponent greater than (211/200)κ pays spatial/temporal
erosion, all receiver dyadic radii, and the natural antidiffusion price. -/
theorem finite_HL_clipped_eventual {A C K κ j R : ℝ}
    (_hA : 1≤A) (_hC : 1≤C) (hK : 1≤K) (hk : 0<κ) (hk₁ : κ≤1)
    (hj : (211/200:ℝ)*κ<j) (hR : 0≤R) :
    let P := C*(21+Real.log (2+A+K))+20
    ∀ᶠ V : ℝ in atTop,
      let L := V^(κ/20)
      let k := K*L^(19/100:ℝ)
      let B := k*L/2
      let r := V^(-(1/3:ℝ))
      1≤V ∧ 1≤L ∧ 1≤k ∧ 1≤B ∧ Real.exp (R+1)≤B ∧
        V^(-κ/8)≤1/4 ∧ P*L^(11/10:ℝ)≤V^(j-κ) ∧ 40*L≤V^(j-κ/4) ∧
        r^2*L≤L^(-(6/25:ℝ)) ∧ (r/k)^2*(2*B)^(3/4:ℝ)≤1 := by
  intro P
  have h₁ := (tendsto_rpow_atTop (show 0<κ/8 by linarith)).eventually (eventually_ge_atTop (4:ℝ))
  have h₂ := (tendsto_rpow_atTop (show 0<j-κ-(κ/20)*(11/10) by linarith only [hj])).eventually (eventually_ge_atTop P)
  have h₃ := (tendsto_rpow_atTop (show 0<j-κ/4-κ/20 by linarith only [hj,hk])).eventually (eventually_ge_atTop (40:ℝ))
  have h₄ := (tendsto_rpow_atTop (show 0<κ/20 by linarith)).eventually (eventually_ge_atTop (2*Real.exp (R+1)))
  filter_upwards [eventually_ge_atTop (1:ℝ),h₁,h₂,h₃,h₄] with V hV c₁ c₂ c₃ c₄
  intro L k B r
  have vp := zero_lt_one.trans_le hV
  obtain ⟨rp,r1,L1,anti,_,_⟩ := finite_HL_first_parameter_prices hV hk hk₁
  change 1≤L at L1
  have lp := zero_lt_one.trans_le L1
  have k1 : 1≤k := one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow L1 (by norm_num))
  have kp := zero_lt_one.trans_le k1
  have Bwide : Real.exp (R+1)≤B := by
    change 2*Real.exp (R+1)≤L at c₄
    dsimp only [B]; linarith only [c₄,le_mul_of_one_le_left lp.le k1]
  have B1 : 1≤B := (Real.one_le_exp (by linarith)).trans Bwide
  have delta : V^(-κ/8)≤1/4 := by
    rw [show -κ/8= -(κ/8) by ring,Real.rpow_neg vp.le]
    simpa only [one_div] using (one_div_le_one_div_of_le (by norm_num) c₁)
  have loss : P*L^(11/10:ℝ)≤V^(j-κ) := by
    dsimp only [L]; rw [←Real.rpow_mul vp.le]
    exact (mul_le_mul_of_nonneg_right c₂ (Real.rpow_nonneg vp.le _)).trans_eq (by rw [←Real.rpow_add vp]; congr 1; ring)
  have width : 40*L≤V^(j-κ/4) :=
    (mul_le_mul_of_nonneg_right c₃ lp.le).trans_eq (by dsimp only [L]; rw [←Real.rpow_add vp]; congr 1; ring)
  refine ⟨hV,L1,k1,B1,Bwide,delta,loss,width,anti,?_⟩
  have eql : 2*B=k*L := by dsimp [B]; ring
  have e : (2*B)^(3/4:ℝ)≤k*L := by
    rw [eql]; exact (Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le k1 L1) (by norm_num : (3/4:ℝ)≤1)).trans_eq (Real.rpow_one _)
  have cap := mul_le_mul_of_nonneg_left e (sq_nonneg (r/k))
  have step : (r/k)^2*(k*L)≤r^2*L := by
    have eq : (r/k)^2*(k*L)=(r^2*L)/k := by field_simp [kp.ne']
    rw [eq]; exact div_le_self (mul_nonneg (sq_nonneg _) lp.le) k1
  exact cap.trans (step.trans (anti.trans (Real.rpow_le_one_of_one_le_of_nonpos L1 (by norm_num))))
end KS.Stability
