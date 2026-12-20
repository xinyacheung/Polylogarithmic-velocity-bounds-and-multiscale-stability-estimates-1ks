import KS.Stability.FiniteIntervals.ProtectedHLFourthCostBudget
namespace KS.Stability
/-- Select the temperature multiplier before L,r and all true caps.
The unstable second order term proportional to temp*η²/ν is kept separate. -/
theorem finite_HL_preselect_temperature (B : ℝ) :
    ∃ K : ℝ, 1≤K ∧ ∀ {L r : ℝ}, 1≤L → r^2≤1 →
      let temp := K/L
      let ν := (L^3)⁻¹
      let η := r^2/L
      0<temp ∧ 1/L≤temp ∧
      (ν/temp^3)*finiteProtectedHLFourthCostCoefficient B 1 (1/16)+4*η/temp≤1/128 ∧
      (ν/temp^3)*(2*(B^2+4)/(4*(1/16 : ℝ)))≤1/512 ∧ η/temp≤1/512 := by
  let c := finiteProtectedHLFourthCostCoefficient B 1 (1/16)
  let d := 2*(B^2+4)/(4*(1/16 : ℝ))
  let K := 2048*(1+|c|+|d|)
  have large : 2048≤K := by dsimp only [K]; linarith [abs_nonneg c,abs_nonneg d]
  have hK : 1≤K := by linarith
  have Kpos : 0<K := by linarith
  refine ⟨K,hK,?_⟩
  intro L r hL hr temp ν η
  have Lpos : 0<L := lt_of_lt_of_le zero_lt_one hL
  have ff : ν/temp^3=1/K^3 := by dsimp only [ν,temp]; field_simp [Kpos.ne',Lpos.ne']
  have ss : η/temp=r^2/K := by dsimp only [η,temp]; field_simp [Kpos.ne',Lpos.ne']
  have cube : K≤K^3 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hK) (show 0≤K*(K+1) by positivity)]
  have Cs (a : ℝ) (ha : 2048*a≤K) : (1/K^3)*a≤1/2048 := by
    rw [one_div_mul_eq_div]
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr; linarith
  have C := Cs c (by dsimp only [K]; linarith [le_abs_self c,abs_nonneg d])
  have D₀ := Cs d (by dsimp only [K]; linarith [le_abs_self d,abs_nonneg c])
  have S : r^2/K≤1/2048 := (div_le_div_iff₀ Kpos (by norm_num)).mpr (by linarith)
  refine ⟨div_pos Kpos Lpos,div_le_div_of_nonneg_right hK Lpos.le,?_,?_,?_⟩
  · rw [ff,show 4*η/temp=4*(η/temp) by ring,ss]
    change (1/K^3)*c+4*(r^2/K)≤1/128
    linarith
  · rw [ff]; change (1/K^3)*d≤1/512; linarith
  · rw [ss]; linarith
end KS.Stability
