import KS.Stability.Reverse.JointLocalShortFootPowers
open Set Filter
namespace KS.Stability

/-- Uniform exponents for the genuine finite grid. The strict short-source
gain pays both the transport distance relative to hV and an oscillation
power on a pair of flanks whose lengths may be A hV V^(κ/6000). -/
theorem reverse_joint_local_grid_powers {κ A B : ℝ} (hk : 0<κ) (Ap : 0≤A) (Bp : 0<B) :
    ∀ᶠ V : ℝ in atTop,∀ h : ℝ,0<h →
      let T := h*V^(κ/3000)
      let H := A*h*V*V^(κ/6000)
      let step := T*V^(1-κ/6000)
      let ρ := Real.sqrt (B*V^(2-κ/500)/h)*Real.sqrt T
      let δ := h*ρ
      let travel := (h+8*T)*ρ
      let K := max (step/T) ((H+2*h*V)/(h+T))+6*ρ
      δ+travel≤h*V/2 ∧ K≤V^(1-κ/12000) := by
  let b := κ/3000
  let u := κ/6000
  let a := 1-κ/1000+b/2
  have ab : a+b<1 := by dsimp only [a,b]; linarith only [hk]
  have au : a≤1-u := by dsimp only [a,b,u]; linarith only [hk]
  have absorb (x y C : ℝ) (xy : x<y) : ∀ᶠ V : ℝ in atTop,C*V^x≤V^y := by
    filter_upwards [eventually_gt_atTop (0:ℝ),(tendsto_rpow_atTop (sub_pos.mpr xy)).eventually (eventually_ge_atTop C)] with V vp big
    have H := mul_le_mul_of_nonneg_right big (Real.rpow_nonneg vp.le x)
    rwa [←Real.rpow_add vp,sub_add_cancel] at H
  filter_upwards [eventually_ge_atTop (1:ℝ),absorb _ _ (20*Real.sqrt B) ab,
    absorb (1-u) (1-κ/12000) (A+3+6*Real.sqrt B) (by dsimp only [u]; linarith only [hk])] with V V1 tube cost
  intro h hp T H step ρ δ travel K
  have vp := zero_lt_one.trans_le V1
  have b1 : 1≤V^b := Real.one_le_rpow V1 (by dsimp only [b]; positivity)
  have u1 : 1≤V^u := Real.one_le_rpow V1 (by dsimp only [u]; positivity)
  have tp : 0<T := mul_pos hp (Real.rpow_pos_of_pos vp _)
  have re : ρ=Real.sqrt B*V^a := by
    dsimp only [ρ,T]
    rw [←Real.sqrt_mul (div_pos (mul_pos Bp (Real.rpow_pos_of_pos vp _)) hp).le]
    have eq : B*V^(2-κ/500)/h*(h*V^b)=B*V^((2-κ/500)+b) := by rw [Real.rpow_add vp]; field_simp
    rw [eq,Real.sqrt_mul Bp.le,Real.sqrt_eq_rpow (V^((2-κ/500)+b)),←Real.rpow_mul vp.le]
    congr 2; dsimp only [a]; ring
  have Rb : ρ*V^b=Real.sqrt B*V^(a+b) := by rw [re,Real.rpow_add vp a b]; ring
  have Ru : ρ≤Real.sqrt B*V^(1-u) := by rw [re]; exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le V1 au) (Real.sqrt_nonneg _)
  have rp : 0≤ρ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have ub : V*V^u=V^b*V^(1-u) := by
    nth_rw 1 [←Real.rpow_one V]; rw [←Real.rpow_add vp,←Real.rpow_add vp]; congr 1; dsimp only [u,b]; ring
  have HH : (H+2*h*V)/(h+T)≤(A+2)*V^(1-u) := by
    apply (div_le_iff₀ (add_pos hp tp)).mpr
    have A0 : 0≤(A+2)*V^(1-u) := mul_nonneg (by linarith only [Ap]) (Real.rpow_nonneg vp.le _)
    have one := mul_le_mul_of_nonneg_left u1 (mul_nonneg hp.le vp.le)
    have eq := congrArg (fun x : ℝ => h*(A+2)*x) ub
    change A*h*V*V^u+2*h*V≤(A+2)*V^(1-u)*(h+h*V^b)
    nlinarith only [one,eq,mul_nonneg A0 hp.le]
  have ss : step/T=V^(1-u) := by dsimp only [step,u]; field_simp
  have upper : max (step/T) ((H+2*h*V)/(h+T))≤(A+3)*V^(1-u) := by
    rw [ss]; apply max_le <;> nlinarith only [HH,Real.rpow_nonneg vp.le (1-u),mul_nonneg Ap (Real.rpow_nonneg vp.le (1-u))]
  constructor
  · rw [Real.rpow_one] at tube
    have R := mul_le_mul_of_nonneg_left b1 rp
    have U : 20*(ρ*V^b)≤V := by rw [Rb]; linarith only [tube]
    change h*ρ+(h+8*(h*V^b))*ρ≤h*V/2
    nlinarith only [mul_le_mul_of_nonneg_left R hp.le,mul_le_mul_of_nonneg_left U hp.le]
  · dsimp only [K]; nlinarith only [upper,Ru,cost]

end KS.Stability

