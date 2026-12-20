import KS.Stability.FiniteIntervals.HLReentryStoppingRate
open Set Filter
namespace KS.Stability
/-- A fixed amplitude threshold pays the entire iteration, with half the
true broad time and space tube left over, and all later normalized fees small. -/
theorem finite_HL_reentry_eventual_budget {κ j F K C P η : ℝ} (hk : 0<κ)
    (hk₁ : κ≤1) (hj : (211/200:ℝ)*κ<j) (_F1 : 1≤F) (K1 : 1≤K)
    (_cp : 0<C) (_pp : 0<P) (ep : 0<η) :
    ∀ᶠ V : ℝ in atTop,
      let r := V^(-(1/3:ℝ))
      let h := r^4*V^j
      let M := (r^3)⁻¹
      let σ := V^(-κ)
      let L := V^(κ/20)
      let k := K*L^(1/6:ℝ)
      let B := k*L/2
      1≤V ∧ F≤B ∧ 2*r^4*L^(13/12:ℝ)≤h*σ/16 ∧
        r*C*P*L^(11/10:ℝ)≤h*M*σ/16 ∧
        r^2*L^(13/24:ℝ)≤η ∧ 16*F^4*K^21*L^(-(1/2:ℝ))≤1 := by
  let G := max 32 (16*C*P)
  have e₁ := (tendsto_rpow_atTop (show 0<j-κ-(κ/20)*(11/10) by linarith only [hj])).eventually (eventually_ge_atTop G)
  have e₂ := (tendsto_rpow_atTop (show 0<κ/20 by linarith)).eventually (eventually_ge_atTop (2*F))
  have e₃ := (tendsto_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).eventually (eventually_ge_atTop η⁻¹)
  have e₄ := (tendsto_rpow_atTop (show 0<κ/40 by linarith)).eventually (eventually_ge_atTop (16*F^4*K^21))
  filter_upwards [eventually_ge_atTop (1:ℝ),e₁,e₂,e₃,e₄] with V hV c₁ c₂ c₃ c₄
  intro r h M σ L k B
  have vp := zero_lt_one.trans_le hV
  have rp : 0<r := Real.rpow_pos_of_pos vp _
  have lp : 0<L := Real.rpow_pos_of_pos vp _
  have L1 : 1≤L := Real.one_le_rpow hV (by positivity)
  have k1 : 1≤k := one_le_mul_of_one_le_of_one_le K1 (Real.one_le_rpow L1 (by norm_num))
  have cap : G*L^(11/10:ℝ)≤V^(j-κ) := by
    dsimp only [L]; rw [←Real.rpow_mul vp.le]
    exact (mul_le_mul_of_nonneg_right c₁ (Real.rpow_nonneg vp.le _)).trans_eq (by rw [←Real.rpow_add vp]; congr 1; ring)
  have s1 : h*σ=r^4*V^(j-κ) := by dsimp only [h,σ]; rw [mul_assoc,←Real.rpow_add vp]; congr 2
  have sc : r^4*M=r := by dsimp only [M]; field_simp [rp.ne']
  have s2 : h*M*σ=r*V^(j-κ) := by
    calc
      _ = M*(h*σ) := by ring
      _ = (r^4*M)*V^(j-κ) := by rw [s1]; ring
      _ = _ := by rw [sc]
  have low : 32*L^(13/12:ℝ)≤V^(j-κ) :=
    (mul_le_mul (le_max_left ..) (Real.rpow_le_rpow_of_exponent_le L1 (by norm_num : (13/12:ℝ)≤11/10)) (Real.rpow_nonneg lp.le _) (show 0≤G from (by norm_num : (0:ℝ)≤32).trans (le_max_left ..))).trans cap
  have wide := (mul_le_mul_of_nonneg_right (le_max_right 32 (16*C*P)) (Real.rpow_nonneg lp.le (11/10:ℝ))).trans cap
  refine ⟨hV,?_,?_,?_,?_,?_⟩
  · change 2*F≤L at c₂; dsimp only [B]; linarith only [c₂,le_mul_of_one_le_left lp.le k1]
  · rw [s1]; nlinarith only [mul_le_mul_of_nonneg_left low (pow_nonneg rp.le 4)]
  · rw [s2]; nlinarith only [mul_le_mul_of_nonneg_left wide rp.le]
  · have rates : r^2*L^(13/24:ℝ)≤V^(-(1/2:ℝ)) := by
      dsimp only [r,L]; rw [←Real.rpow_natCast (V^(-(1/3:ℝ))) 2,←Real.rpow_mul vp.le,←Real.rpow_mul vp.le,←Real.rpow_add vp]
      apply Real.rpow_le_rpow_of_exponent_le hV; norm_num; linarith only [hk₁]
    apply rates.trans
    rw [Real.rpow_neg vp.le]
    exact (inv_le_comm₀ (Real.rpow_pos_of_pos vp _) ep).mpr c₃
  · have eq : L^(-(1/2:ℝ))=(V^(κ/40))⁻¹ := by
      dsimp only [L]; rw [←Real.rpow_mul vp.le,←Real.rpow_neg vp.le]; congr 1; ring
    rw [eq,←div_eq_mul_inv]; exact (div_le_one (Real.rpow_pos_of_pos vp _)).mpr c₄
end KS.Stability
