import KS.Stability.FiniteIntervals.HLActualBirthGeometry
namespace KS.Stability
/-- Clipping the common-birth age at V^(κ/8) simultaneously pays every
dyadic logarithmic summand and puts the entire old time/space guard inside
the height-envelope scale h,hM. -/
theorem finite_HL_clipped_reserve {V κ j r h Q L : ℝ} (hV : 1≤V)
    (hk : 0<κ) (hk₁ : κ≤1) (hj : 0≤j) (hr : 0<r) (hh : 0<h)
    (old : r^2=V^(-(2/3:ℝ))) (age : h/r^4=V^j)
    (outer : Q/r=V^(j-κ/4)) (small : L=V^(κ/20)) :
    let M := (r^3)⁻¹
    let δ := V^(-κ/8)
    let σ := V^(-κ/8)
    r^2≤δ ∧ 0<δ ∧ r^3*Q/δ=h*σ ∧
      3*Q/δ+2*Q≤5*(h*M)*σ ∧
      (Real.log (Q/r)/Real.log 2)*δ≤(16*j/(κ*Real.log 2))*L^(-(6/25:ℝ)) := by
  intro M δ σ
  have vp := zero_lt_one.trans_le hV
  have ep : 0<δ := Real.rpow_pos_of_pos vp _
  have ep1 : δ≤1 := Real.rpow_le_one_of_one_le_of_nonpos hV (by linarith)
  have he : r^2≤δ := by rw [old]; apply Real.rpow_le_rpow_of_exponent_le hV; linarith
  have qeq : Q=r*V^(j-κ/4) := by rw [←outer]; field_simp [hr.ne']
  have heq : h=r^4*V^j := by rw [←age]; field_simp [hr.ne']
  have qp : 0<Q := by rw [qeq]; positivity
  have qscale : Q/δ=h*M*σ := by
    rw [qeq,heq]; dsimp only [δ,M,σ]
    rw [mul_div_assoc,←Real.rpow_sub vp,show j-κ/4- -κ/8=j+ -κ/8 by ring,Real.rpow_add vp]
    field_simp [hr.ne']
  have qle : Q≤Q/δ := (le_div_iff₀ ep).mpr (mul_le_of_le_one_right qp.le ep1)
  have time : r^3*Q/δ=h*σ := by rw [mul_div_assoc,qscale]; dsimp [M]; field_simp [hr.ne']
  refine ⟨he,ep,time,?_,?_⟩
  · rw [show 3*Q/δ=3*(Q/δ) by ring,qscale]
    rw [qscale] at qle
    linarith only [qle]
  · have positive : 0<κ/16 := by linarith
    have H := Real.log_le_rpow_div vp.le positive
    have scale := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H hj) ep.le
    have pow' : V^(κ/16)*δ=V^(-κ/16) := by dsimp [δ]; rw [←Real.rpow_add vp]; congr 1; ring
    have compare : V^(-κ/16)≤L^(-(6/25:ℝ)) := by
      rw [small,←Real.rpow_mul vp.le]; apply Real.rpow_le_rpow_of_exponent_le hV; linarith
    have lg : Real.log (Q/r)≤j*Real.log V := by
      rw [outer,Real.log_rpow vp]; exact mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg hV)
    have log2 := Real.log_pos (by norm_num : (1:ℝ)<2)
    have first := mul_le_mul_of_nonneg_right lg ep.le
    have re : j*(V^(κ/16)/(κ/16))*δ=(16*j/κ)*(V^(κ/16)*δ) := by ring
    rw [re,pow'] at scale
    have last := mul_le_mul_of_nonneg_left compare (show 0≤16*j/κ by positivity)
    have div := div_le_div_of_nonneg_right (first.trans (scale.trans last)) log2.le
    convert div using 1 <;> ring
end KS.Stability
