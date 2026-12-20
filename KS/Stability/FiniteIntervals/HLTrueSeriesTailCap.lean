import KS.Stability.ShockProfiles.SeriesTrueTail
open Complex Real Filter
namespace KS.Stability
/-- Uniform right tail for the *actual* normalized shooting series and
its first two differentiated series. The same constants work for every
permitted shooting datum and small nonnegative viscosity. -/
theorem finite_HL_true_series_tail_cap {ε r : ℝ} (ep : 0≤ε) (small : ε≤1/100)
    (rl : 99/100≤r) (ru : r≤1) (root : r^3+ε*r=1) :
    let z : ℂ:=⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    ∀ ζ : ℂ, ‖ζ‖≤1/2 → ∀ x : ℝ,0≤x → ∀ j : ℕ,j≤2 →
      ‖∑' n,shockSpatialLayer ε z ζ j n x‖≤6*Real.exp (-(1/3:ℝ)*x) := by
  intro z ζ zp x xp j j2
  obtain ⟨r',rl',ru',root',mass⟩:=shock_series_true_all_degrees ep small
  have rp : 0≤r:=by linarith
  have rp' : 0≤r':=by linarith
  have equal : r=r':=by
    rcases lt_trichotomy r r' with lt|eq|gt
    · have h:=pow_lt_pow_left₀ lt rp (by decide : (3:ℕ)≠0)
      linarith only [h,root,root',mul_le_mul_of_nonneg_left lt.le ep]
    · exact eq
    · have h:=pow_lt_pow_left₀ gt rp' (by decide : (3:ℕ)≠0)
      linarith only [h,root,root',mul_le_mul_of_nonneg_left gt.le ep]
  subst r'
  change ∀ n : ℕ,shockRowMass (shockCoefficients ε z) n≤(1/5:ℝ)^n at mass
  have sc:=Real.sq_sqrt (show 0≤3*r^2+4*ε by positivity)
  have zn : ‖z‖≤1.01 := by
    have H:=Complex.sq_norm z
    change ‖z‖^2=r/2*(r/2)+(Real.sqrt (3*r^2+4*ε)/2)*(Real.sqrt (3*r^2+4*ε)/2) at H
    nlinarith only [H,sc,small,mul_nonneg (sub_nonneg.mpr ru) (show 0≤1+r by linarith),norm_nonneg z]
  let M:=Real.exp ((1/3:ℝ)*x)
  have mp : 0<M:=Real.exp_pos _
  let f:=fun n=>shockSpatialLayer ε z ζ j n x
  have bound (n : ℕ) : ‖M • f n‖≤(1.01*((1:ℕ):ℝ)+(1.01:ℝ)*(n:ℝ))^2*(1/5:ℝ)^n := by
    have H:=shock_series_spatial_mode_bound ε z ζ j n x zn zp
    have base : 1≤(1.01:ℝ)*((n:ℝ)+1):=by nlinarith only [Nat.cast_nonneg n (α:=ℝ)]
    have p:=pow_le_pow_right₀ base j2
    have zm : 1/3≤z.re:=by change 1/3≤r/2;linarith
    have dec : M*Real.exp (-(((n:ℝ)+1)*z.re)*x)≤1:=by
      dsimp only [M];rw [←Real.exp_add,Real.exp_le_one_iff]
      have P : 1/3≤((n:ℝ)+1)*z.re:=by nlinarith only [zm,mul_nonneg (Nat.cast_nonneg n (α:=ℝ)) (by linarith only [zm] : 0≤z.re)]
      nlinarith only [mul_le_mul_of_nonneg_right P xp]
    rw [norm_smul,Real.norm_of_nonneg mp.le]
    calc
      M*‖f n‖≤M*(shockRowMass (shockCoefficients ε z) n*(1.01*((n:ℝ)+1))^j*Real.exp (-(((n:ℝ)+1)*z.re)*x)) :=
        mul_le_mul_of_nonneg_left H mp.le
      _ = (shockRowMass (shockCoefficients ε z) n*(1.01*((n:ℝ)+1))^j)*(M*Real.exp (-(((n:ℝ)+1)*z.re)*x)) := by ring
      _ ≤ shockRowMass (shockCoefficients ε z) n*(1.01*((n:ℝ)+1))^j :=
        mul_le_of_le_one_right (mul_nonneg (by dsimp only [shockRowMass];positivity) (by positivity)) dec
      _ ≤ (1/5:ℝ)^n*(1.01*((n:ℝ)+1))^2:=mul_le_mul (mass n) p (by positivity) (by positivity)
      _ = _ := by push_cast;ring
  have tail:=shock_series_derivative_tail 1 2 (by decide) 1.01 (by norm_num) (fun n=>M • f n)
    (fun n=>by simpa only [Nat.cast_one,Nat.add_sub_cancel_left,one_mul,mul_add] using bound n) (by norm_num)
  have sf : Summable f:=by
    have H:=tail.1.const_smul M⁻¹
    simpa only [←smul_assoc,smul_eq_mul,inv_mul_cancel₀ mp.ne',one_smul] using H
  have estimate:=tail.2
  rw [sf.tsum_const_smul,norm_smul,Real.norm_of_nonneg mp.le] at estimate
  norm_num at estimate
  have small' : M*‖∑' n,f n‖≤6:=by linarith only [estimate]
  have ret:=mul_le_mul_of_nonneg_left small' (inv_nonneg.mpr mp.le)
  rw [←mul_assoc,inv_mul_cancel₀ mp.ne',one_mul] at ret
  simpa only [M,neg_mul,Real.exp_neg,mul_comm (6:ℝ)] using ret
end KS.Stability