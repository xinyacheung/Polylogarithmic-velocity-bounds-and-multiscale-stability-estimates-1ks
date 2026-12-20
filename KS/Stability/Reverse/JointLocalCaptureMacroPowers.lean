import KS.Stability.Reverse.JointLocalCapturePowers
open Set Filter
namespace KS.Stability

/-- One grid spacing and one clock before the macro-window work
simultaneously for all its terminal times, with the same depth radius. -/
theorem reverse_joint_local_capture_macro_powers {κ θ C B N : ℝ} (hk : 0<κ)
    (θp : 0≤θ) (ht : θ<κ/12000) (C1 : 1≤C) (Bp : 0<B) (Np : 0<N) :
    ∀ᶠ V : ℝ in atTop,∀ h : ℝ,0<h →
      let T₀ := h*V^(κ/3000)
      let τ := h*V^(-θ)/(16*C)
      let D := h*V^(2-θ)
      let A := D/(8*V)/h
      let k := Real.sqrt (N*V^(2-κ/500)/h)
      let step := T₀*V^(1-κ/6000)
      ∀ T∈Icc T₀ (2*T₀),
      let t := T-τ
      let ρ := k*Real.sqrt t
      let δ := h*ρ
      let B' := (h+8*t)*ρ
      0<t ∧ t≤T ∧ T-t≤D/(8*C*V^2) ∧ B*V^(2-κ/500)/A≤A/4 ∧
        6*ρ≤A ∧ δ+B'<h*A/4 ∧ δ+B'≤(A/2)*(T-t) ∧ step<t*A := by
  have Cp := zero_lt_one.trans_le C1
  filter_upwards [eventually_ge_atTop (1:ℝ),
    reverse_joint_local_capture_powers hk θp ht C1 Bp (show 0<64*N by positivity)] with V V1 raw
  intro h hp T₀ τ D A k step T htT t ρ δ B'
  have vp := zero_lt_one.trans_le V1
  let t₀ := T₀-τ
  let ρ₀ := Real.sqrt (64*N*V^(2-κ/500)/h)*Real.sqrt t₀
  obtain ⟨t₀p,bound,dur,mid,noise,dist,clk,wide⟩ := raw h hp
  change 0<t₀ at t₀p
  change T₀-t₀≤D/(8*C*V^2) at dur
  change 6*ρ₀≤A at noise
  change h*ρ₀+(h+8*t₀)*ρ₀<h*A/4 at dist
  change h*ρ₀+(h+8*t₀)*ρ₀≤(A/2)*(T₀-t₀) at clk
  change step<t₀*A at wide
  have τp : 0<τ := div_pos (mul_pos hp (Real.rpow_pos_of_pos vp _)) (by positivity)
  have old : h≤T₀ := by
    have H := Real.one_le_rpow V1 (show 0≤κ/3000 by positivity)
    dsimp only [T₀]; nlinarith only [mul_le_mul_of_nonneg_left H hp.le]
  have span : 2*τ≤h := by
    dsimp only [τ]; rw [mul_div_assoc']; apply (div_le_iff₀ (show 0<16*C by positivity)).mpr
    have n := Real.rpow_le_one_of_one_le_of_nonpos V1 (neg_nonpos.mpr θp)
    nlinarith only [mul_le_mul_of_nonneg_left n hp.le,mul_le_mul_of_nonneg_left C1 hp.le,hp]
  have timer : T-t=T₀-t₀ := by dsimp only [t,t₀]; ring
  have tge : t₀≤t := by dsimp only [t,t₀]; linarith only [htT.1]
  have tmax : t≤4*t₀ := by dsimp only [t,t₀]; linarith only [htT.2,span,old,hp]
  have kpos : 0≤k := Real.sqrt_nonneg _
  have rhoeight : ρ₀=8*k*Real.sqrt t₀ := by
    dsimp only [ρ₀,k]; rw [show 64*N*V^(2-κ/500)/h=64*(N*V^(2-κ/500)/h) by ring,Real.sqrt_mul (by norm_num : (0:ℝ)≤64)]
    rw [show (64:ℝ)=8^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤8)]
  have root : Real.sqrt t≤2*Real.sqrt t₀ := by
    rw [show (2:ℝ)=Real.sqrt 4 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤2)],←Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]; exact Real.sqrt_le_sqrt tmax
  have less : 4*ρ≤ρ₀ := by
    rw [rhoeight]; dsimp only [ρ]; nlinarith only [mul_le_mul_of_nonneg_left root kpos]
  have rn : 0≤ρ := mul_nonneg kpos (Real.sqrt_nonneg _)
  have tube : δ+B'≤h*ρ₀+(h+8*t₀)*ρ₀ := by
    dsimp only [δ,B']
    nlinarith only [mul_le_mul_of_nonneg_left tmax rn,mul_le_mul_of_nonneg_left less t₀p.le,
      mul_le_mul_of_nonneg_left less hp.le,mul_nonneg hp.le rn]
  have an : 0≤A := div_nonneg (div_nonneg (mul_nonneg hp.le (Real.rpow_nonneg vp.le _)) (by positivity)) hp.le
  refine ⟨t₀p.trans_le tge,by dsimp only [t]; linarith only [τp],timer ▸ dur,mid,?_,tube.trans_lt dist,?_,?_⟩
  · linarith only [less,rn,noise]
  · rw [timer]; exact tube.trans clk
  · exact wide.trans_le (mul_le_mul_of_nonneg_right tge an)

end KS.Stability

