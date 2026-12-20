import KS.Stability.FiniteIntervals.HLFirstParameterPrices
namespace KS.Stability
/-- Uniformly pay the slow-frame comparison for any positive natural age,
including ages below one. One thermal scale is chosen for the whole box. -/
theorem finite_HL_lower_natural_rate {K Z τ r : ℝ} (k1 : 1≤K) (z1 : 1≤Z) (hτ : 0<τ) :
    let L := max 1 τ
    let b := τ/L
    let ν := (L^3)⁻¹
    let η := r^2/L
    let temp := K/L
    let A := Real.sqrt (Z*temp*(1+Real.log L))
    let B := 256*temp*η^2/ν
    let C := 5*Real.sqrt (3*Z*K)+256*K
    L*(4*A*Real.sqrt b+(A+B)*b)≤C*(Real.sqrt (τ*Real.log (2+τ))+(r^2)^2*τ) := by
  intro L b ν η temp A B C
  have l1 : 1≤L := le_max_left .. 
  have lp := zero_lt_one.trans_le l1
  have kp := zero_lt_one.trans_le k1
  have zp := zero_lt_one.trans_le z1
  have bp : 0<b := div_pos hτ lp
  have b1 : b≤1 := (div_le_one lp).mpr (le_max_right ..)
  have bs := Real.sq_sqrt bp.le
  have s0 := Real.sqrt_nonneg b
  have bsmall : b≤Real.sqrt b := by
    have root1 : Real.sqrt b≤1 := (Real.sqrt_le_one).mpr b1
    nlinarith only [bs,mul_le_mul_of_nonneg_right root1 s0]
  have llog := Real.log_nonneg l1
  have lg : 0≤Real.log (2+τ) := Real.log_nonneg (by linarith only [hτ])
  have large : 1+Real.log L≤3*Real.log (2+τ) := by
    have t := Real.log_le_log (by norm_num : (0:ℝ)<2) (show 2≤2+τ by linarith)
    have h := Real.log_le_log lp (show L≤2+τ from max_le (by linarith) (by linarith))
    have two := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at two; linarith only [t,h,two]
  have qa : A^2=Z*temp*(1+Real.log L) := Real.sq_sqrt (by dsimp only [temp]; positivity)
  have ap : 0≤A := Real.sqrt_nonneg _
  let M := Real.sqrt (3*Z*K)
  let N := Real.sqrt (τ*Real.log (2+τ))
  have mm : M^2=3*Z*K := Real.sq_sqrt (by positivity)
  have nn : N^2=τ*Real.log (2+τ) := Real.sq_sqrt (by positivity)
  have ps : (L*A*Real.sqrt b)^2=(Z*K*τ)*(1+Real.log L) := by
    rw [mul_pow,mul_pow,qa,bs]; dsimp [temp,b]; field_simp [lp.ne']
  have dom : L*A*Real.sqrt b≤M*N := by
    apply (sq_le_sq₀ (by positivity) (show 0≤M*N by dsimp [M,N]; positivity)).mp
    rw [ps,mul_pow,mm,nn]
    nlinarith only [mul_le_mul_of_nonneg_left large (show 0≤Z*K*τ by positivity)]
  have lin : L*(B*b)=256*K*((r^2)^2*τ) := by dsimp [B,b,temp,ν,η]; field_simp [lp.ne']
  have disc : 0≤(r^2)^2*τ := by positivity
  have Mn : 0≤M := Real.sqrt_nonneg _
  have Nn : 0≤N := Real.sqrt_nonneg _
  change _≤(5*M+256*K)*(N+(r^2)^2*τ)
  nlinarith only [dom,lin,mul_le_mul_of_nonneg_left bsmall (mul_nonneg lp.le ap),mul_nonneg Mn disc,mul_nonneg kp.le Nn]
end KS.Stability
