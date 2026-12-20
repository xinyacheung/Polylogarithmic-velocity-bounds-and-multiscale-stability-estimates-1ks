import KS.Stability.Localization.InteractionTimePrice
namespace KS.Stability
/-- Uniform scalar absorption of the two measured local inequalities.
The outermost layer needs only its actual cubic and bending, without
an independent quartic derivative estimate there. -/
theorem local_interaction_shell_absorb {A C : ℝ} (a1 : 1≤A) (c1 : 1≤C) :
    ∃ α P : ℝ,0<α ∧ 1≤P ∧ ∀ {d k H : ℝ},0≤H →
    d≤A*(1+H) → k≤12+4*Real.sqrt (C*(1+H/α+H)) → k+α*d≤P+H/2 := by
  let α := (8*A)⁻¹
  have ap : 0<α := by dsimp [α]; positivity
  have cp := zero_le_one.trans c1
  let L := C*(1+α⁻¹)
  have lp : 0≤L := mul_nonneg cp (by positivity)
  have coeff : α*A=1/8 := by dsimp [α]; field_simp [zero_lt_one.trans_le a1 |>.ne']
  refine ⟨α,13+16*L,ap,by linarith only [lp],?_⟩
  intro d k H hp dd kk
  have sq : C*(1+H/α+H)≤L*(1+H) := by
    dsimp only [L]; rw [div_eq_mul_inv]
    nlinarith only [mul_nonneg cp (inv_nonneg.mpr ap.le)]
  have widen := Real.sqrt_le_sqrt sq
  rw [Real.sqrt_mul lp] at widen
  have v0 : 0≤1+H := by linarith only [hp]
  have young := sq_nonneg (4*Real.sqrt L-Real.sqrt (1+H)/2)
  have paid : 4*Real.sqrt (C*(1+H/α+H))≤16*L+(1+H)/4 := by
    nlinarith only [widen,young,Real.sq_sqrt lp,Real.sq_sqrt v0]
  have damp := mul_le_mul_of_nonneg_left dd ap.le
  rw [←mul_assoc,coeff] at damp
  linarith only [kk,paid,damp,hp]
/-- A fixed-time family of spatial layers. The outer polynomial price is
discounted exactly by 2⁻ⁿ, uniformly in the number of cells. -/
theorem local_interaction_shell_iterate (F : ℕ→ℝ) {P : ℝ} (step : ∀ i,F i≤P+F (i+1)/2) :
    ∀ n : ℕ,F 0≤2*P+(F n-2*P)/(2:ℝ)^n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    apply ih.trans
    have H := div_le_div_of_nonneg_right (step n) (by positivity : 0≤(2:ℝ)^n)
    rw [pow_succ]
    have nz : (2:ℝ)^n≠0 := by positivity
    field_simp [nz] at H ⊢
    nlinarith only [step n]
end KS.Stability
