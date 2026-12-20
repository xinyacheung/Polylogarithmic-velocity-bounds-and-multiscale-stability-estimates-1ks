import KS.Stability.Reverse.JointLocalMacroComparison
open Set Filter
namespace KS.Stability

/-- Uniform two-wing source, travel and sampling budgets on each terminal
time of a macro-window with one fixed grid step. -/
theorem reverse_joint_local_macro_measured_budget {κ θ A B N C : ℝ} (hk : 0<κ)
    (ht : θ<κ/12000) (Ap : 0≤A) (Bp : 0<B) (Np : 0<N) (Cp : 0≤C) :
    ∀ᶠ V : ℝ in atTop,∀ h : ℝ,0<h →
      let T₀ := h*V^(κ/3000)
      let H := A*h*V*V^(κ/6000)
      let rad := h*V*V^(κ/6000)
      let step := T₀*V^(1-κ/6000)
      ∀ T∈Icc T₀ (2*T₀),
      let ρ := Real.sqrt (B*V^(2-κ/500)/h)*Real.sqrt T
      let K := max (step/T) ((H+2*h*V)/(h+T))+6*ρ
      let err := N*V^(2-κ/500)*T
      let d := Real.sqrt (err*h)
      h*ρ+(h+8*T)*ρ≤h*V/2 ∧ K≤V^(1-κ/12000) ∧
        (2*h*V+h*V)/(h+T)+4*err/d+2*d/h+(K+V*h*K*(C/rad))≤V^(1-θ)/2 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    reverse_joint_local_grid_powers hk Ap (show 0<16*B by positivity),
    reverse_joint_local_measured_margin hk ht Ap (show 0<16*B by positivity) (show 0<16*N by positivity) Cp] with V V1 grid loss
  intro h hp T₀ H rad step T hT ρ K err d
  have vp := zero_lt_one.trans_le V1
  have tp : 0<T₀ := mul_pos hp (Real.rpow_pos_of_pos vp _)
  have Hp : 0≤H := mul_nonneg (mul_nonneg (mul_nonneg Ap hp.le) vp.le) (Real.rpow_nonneg vp.le _)
  have sp : 0≤step := mul_nonneg tp.le (Real.rpow_nonneg vp.le _)
  have rpos : 0<rad := mul_pos (mul_pos hp vp) (Real.rpow_pos_of_pos vp _)
  let rB := Real.sqrt (16*B*V^(2-κ/500)/h)*Real.sqrt T₀
  let K₀ := max (step/T₀) ((H+2*h*V)/(h+T₀))+6*rB
  let e₀ := 16*N*V^(2-κ/500)*T₀
  let d₀ := Real.sqrt (e₀*h)
  have b := reverse_joint_local_macro_comparison hp tp hT vp.le Hp sp
    (mul_pos Bp (Real.rpow_pos_of_pos vp (2-κ/500)))
  have n := reverse_joint_local_macro_comparison hp tp hT vp.le Hp sp
    (mul_pos Np (Real.rpow_pos_of_pos vp (2-κ/500)))
  dsimp only at b n
  rw [←mul_assoc (16:ℝ) B] at b
  rw [←mul_assoc (16:ℝ) N] at n
  obtain ⟨dist,kB,_⟩ := b
  change h*ρ+(h+8*T)*ρ≤h*rB+(h+8*T₀)*rB at dist
  change K≤K₀ at kB
  have nn := n.2.2
  change (2*h*V+h*V)/(h+T)+4*err/d+2*d/h≤(2*h*V+h*V)/(h+T₀)+4*e₀/d₀+2*d₀/h at nn
  have pp := loss h hp
  change (2*h*V+h*V)/(h+T₀)+4*e₀/d₀+2*d₀/h+(K₀+V*h*K₀*(C/rad))≤V^(1-θ)/2 at pp
  refine ⟨dist.trans (grid h hp).1,kB.trans (grid h hp).2,?_⟩
  nlinarith only [pp,nn,kB,mul_le_mul_of_nonneg_right kB (mul_nonneg (mul_nonneg vp.le hp.le) (div_nonneg Cp rpos.le))]

end KS.Stability
