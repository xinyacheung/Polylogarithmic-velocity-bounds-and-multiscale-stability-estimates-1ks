import KS.Stability.Reverse.JointLocalGridPowers
open Set Filter
namespace KS.Stability

/-- After fixing the short source gain, the loss from the two measured
flanks is less than one half of the threshold for a strong main mark. -/
theorem actual_deep_wing_coarse_measured_margin {κ θ A B N C : ℝ} (hk : 0<κ)
    (ht : θ<κ/12000) (Ap : 0≤A) (Bp : 0<B) (Np : 0<N) (Cp : 0≤C) :
    ∀ᶠ V : ℝ in atTop,∀ h : ℝ,0<h →
      let T := h*V^(κ/3000)
      let H := A*h*V*V^(κ/6000)
      let rad := h*V*V^(κ/6000)
      let step := T*V^(1-κ/6000)
      let ρ := Real.sqrt (B*V^(2-κ/500)/h)*Real.sqrt T
      ∀ m : ℝ,0≤m → m≤V^(κ/12000) →
      let K := max ((m*step)/T) ((H+2*h*V)/(h+T))+6*ρ
      let err := N*V^(2-κ/500)*T
      let d := Real.sqrt (err*h)
      (2*h*V+h*V)/(h+T)+4*err/d+2*d/h+(K+V*h*K*(C/rad))≤V^(1-θ)/16 := by
  let e := 1-κ/12000
  let D := 16*(6+2*C)
  have gain : 0<(1-θ)-e := by dsimp only [e]; linarith only [ht]
  filter_upwards [eventually_ge_atTop (1:ℝ),reverse_joint_local_grid_powers hk Ap Bp,
    reverse_joint_local_grid_powers hk Ap Np,(tendsto_rpow_atTop gain).eventually (eventually_ge_atTop D)] with V V1 first second gainV
  intro h hp T H rad step ρ m mp msmall K err d
  have vp := zero_lt_one.trans_le V1
  have tp : 0<T := mul_pos hp (Real.rpow_pos_of_pos vp _)
  have rp : 0<rad := mul_pos (mul_pos hp vp) (Real.rpow_pos_of_pos vp _)
  let rN := Real.sqrt (N*V^(2-κ/500)/h)*Real.sqrt T
  have sq : rN^2=err/h := by
    dsimp only [rN,err]; rw [mul_pow,Real.sq_sqrt (div_pos (mul_pos Np (Real.rpow_pos_of_pos vp _)) hp).le,Real.sq_sqrt tp.le]; ring
  have np : 0<rN := mul_pos (Real.sqrt_pos.mpr (div_pos (mul_pos Np (Real.rpow_pos_of_pos vp _)) hp)) (Real.sqrt_pos.mpr tp)
  have eq : d=h*rN := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hp.le np.le)).mp
    change (Real.sqrt (err*h))^2=(h*rN)^2
    have er : 0≤err := mul_nonneg (mul_nonneg Np.le (Real.rpow_nonneg vp.le _)) tp.le
    rw [mul_pow,Real.sq_sqrt (mul_nonneg er hp.le),sq]
    field_simp
  have balance : 4*err/d+2*d/h=6*rN := by rw [eq]; field_simp [np.ne']; field_simp at sq; nlinarith only [sq]
  have sp : 0≤step/T := div_nonneg (mul_nonneg tp.le (Real.rpow_nonneg vp.le _)) tp.le
  have original := (first h hp).2
  have epow : V^(κ/12000)*V^(1-κ/6000)=V^e := by
    rw [←Real.rpow_add vp]; congr 1; dsimp only [e]; ring
  have coarse : (m*step)/T≤V^e := by
    have H := mul_le_mul_of_nonneg_right msmall (Real.rpow_nonneg vp.le (1-κ/6000))
    rw [epow] at H
    dsimp only [step]
    convert H using 1
    field_simp [tp.ne']
  have ρp : 0≤ρ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have oldK : max (step/T) ((H+2*h*V)/(h+T))+6*ρ≤V^e := original
  have side : (H+2*h*V)/(h+T)≤V^e := by
    linarith only [oldK,ρp,le_max_right (step/T) ((H+2*h*V)/(h+T))]
  have noise : 6*ρ≤V^e := by linarith only [oldK,sp.trans (le_max_left (step/T) ((H+2*h*V)/(h+T)))]
  have kfree : K≤2*V^e := by
    exact (add_le_add (max_le coarse side) noise).trans_eq (by ring)
  have en := (second h hp).2
  have smax := sp.trans (le_max_left (step/T) ((H+2*h*V)/(h+T)))
  have rr : 6*rN≤V^e := by
    change max (step/T) ((H+2*h*V)/(h+T))+6*rN≤V^e at en
    linarith only [smax,en]
  have msp : 0≤(m*step)/T := div_nonneg (mul_nonneg mp (mul_nonneg tp.le (Real.rpow_nonneg vp.le _))) tp.le
  have kn : 0≤K := add_nonneg (msp.trans (le_max_left _ _)) (mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  have rd : h*V≤rad := by
    have H := Real.one_le_rpow V1 (show 0≤κ/6000 by positivity)
    dsimp only [rad]; nlinarith only [mul_le_mul_of_nonneg_left H (mul_nonneg hp.le vp.le)]
  have CK : V*h*K*(C/rad)≤2*C*V^e := by
    rw [←mul_div_assoc]; apply (div_le_iff₀ rp).mpr
    nlinarith only [mul_le_mul_of_nonneg_right rd (mul_nonneg kn Cp),
      mul_le_mul_of_nonneg_right kfree (mul_nonneg Cp rp.le)]
  have he : V≤V^(κ/3000)*V^e := by
    rw [←Real.rpow_add vp]; conv_lhs => rw [←Real.rpow_one V]
    apply Real.rpow_le_rpow_of_exponent_le V1; dsimp only [e]; linarith only [hk]
  have main : (2*h*V+h*V)/(h+T)≤3*V^e := by
    apply (div_le_iff₀ (add_pos hp tp)).mpr; dsimp only [T]
    nlinarith only [mul_le_mul_of_nonneg_left he hp.le,mul_nonneg hp.le (Real.rpow_nonneg vp.le e)]
  have g := mul_le_mul_of_nonneg_right gainV (Real.rpow_nonneg vp.le e)
  rw [←Real.rpow_add vp,sub_add_cancel] at g
  dsimp only [D] at g
  linarith only [balance,main,rr,kfree,CK,g]

end KS.Stability

