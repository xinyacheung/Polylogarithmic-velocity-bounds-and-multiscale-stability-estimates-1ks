import KS.Stability.Flanks.JumpChart

open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- The measured parameter term fits the existing two-term chart
price pointwise. The true centered-energy majorant is expanded
once into the real core-strip width and the chart's same two wings.
The two constant terms both have exponent 3-2/24000. -/
theorem actual_deep_wing_macro_parameter_chart_price
    {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ} {j:PhysicalFiniteHeightLayer φ hφ}
    (w:MacroFlankGateChart j) {h B B₁ Cw Cd Cl Cq τ : ℝ} (vp : 1≤w.V)
    (rad : w.rad=h*w.V*w.V^(1/12000:ℝ))
    (cp : 0≤Cq) (_cw : 0≤Cw)
    (Φ ξ mL mR : ℝ→ℝ) :
    let V := w.V
    let r := w.rad
    let S₀ := 2*V^(1-1/24000:ℝ)
    let g := macroFlankAmplitudeGate w.floor (w.A τ)
    let a := max (w.floor/4) (w.A τ)
    let Y := fun x=>physicalKSHeightSlope φ hφ τ x-(w.mid τ+a*Φ (a^(1/3:ℝ)*(x-ξ τ)))
    let ψ := macroFlankShapeCutoff r (w.lab τ)
    let X := g*(∫ x in w.pre..w.post,(ψ x)^2*|Y x|)
    let Q := w.spike h mL mR τ
    let J := macroFlankGateMajorant j w.Y mL mR w.s V h r B τ
    let C := max 1 B₁
    0≤X → 0≤Q → X≤Cd*V*r → X^2≤Cw*r*J →
    |deriv w.mid τ|+|deriv w.A τ|≤Cl*V*S₀/r+Cq/r^2*Q →
    (|deriv w.mid τ|+B₁*|deriv w.A τ|)*X≤
      w.price h (Cw*B+(C*Cl)^2) (Cw*(2+12*macroFlankKernelCap)+C*Cq*Cd) mL mR τ := by
  intro V r S₀ g a Y ψ X Q J C Xp Qp Xb X2 raw
  have Vp : 0<V := zero_lt_one.trans_le vp
  have rp : 0<r := w.rp
  have cp₀ : 0≤C := zero_le_one.trans (le_max_left ..)
  let μ := V/r^2
  let L := C*Cl*V*S₀/r
  have mp : 0<μ := by dsimp only [μ]; positivity
  have H₁ := mul_le_mul_of_nonneg_right (show 1≤C from le_max_left ..) (abs_nonneg (deriv w.mid τ))
  have H₂ := mul_le_mul_of_nonneg_right (show B₁≤C from le_max_right ..) (abs_nonneg (deriv w.A τ))
  have rate : |deriv w.mid τ|+B₁*|deriv w.A τ|≤L+(C*Cq/r^2)*Q := by
    have small : |deriv w.mid τ|+B₁*|deriv w.A τ|≤C*(|deriv w.mid τ|+|deriv w.A τ|) := by
      nlinarith only [H₁,H₂]
    exact (small.trans (mul_le_mul_of_nonneg_left raw cp₀)).trans_eq (by dsimp only [L]; ring)
  have pay : L*X≤μ*X^2+L^2/(4*μ) := by
    have u := (le_div_iff₀ (show 0<4*μ by positivity)).2
      (show (L*X-μ*X^2)*(4*μ)≤L^2 by nlinarith only [sq_nonneg (2*μ*X-L)])
    linarith only [u]
  have pay' := pay.trans (add_le_add (mul_le_mul_of_nonneg_left X2 mp.le) le_rfl)
  have Qprice := mul_le_mul_of_nonneg_left Xb
    (mul_nonneg (div_nonneg (mul_nonneg cp₀ cp) (sq_nonneg r)) Qp)
  have R : (|deriv w.mid τ|+B₁*|deriv w.A τ|)*X≤
      μ*(Cw*r*J)+L^2/(4*μ)+(C*Cq/r^2)*Q*(Cd*V*r) := by
    calc
      _ ≤ (L+(C*Cq/r^2)*Q)*X := mul_le_mul_of_nonneg_right rate Xp
      _ = L*X+(C*Cq/r^2)*Q*X := by ring
      _ ≤ _ := add_le_add pay' Qprice
  have Rd : r=h*V*V^(1/12000:ℝ) := rad
  have hv : V*h*V^2*V/r=V^(3-2/24000:ℝ) := by
    have ex : V^(3-2/24000:ℝ)*V^(1/12000:ℝ)=V^3 := by
      calc
        _ = V^(3:ℝ) := by rw [←Real.rpow_add Vp,show (3:ℝ)-2/24000+1/12000=3 by norm_num]
        _ = _ := by simp
    apply (div_eq_iff rp.ne').2
    rw [Rd]
    linear_combination -(h*V)*ex
  have exS : V*S₀^2/4=V^(3-2/24000:ℝ) := by
    have ex : V*(V^(1-1/24000:ℝ))^2=V^(3-2/24000:ℝ) := by
      conv_lhs => lhs;rw [←Real.rpow_one V]
      rw [←Real.rpow_natCast,←Real.rpow_mul Vp.le,←Real.rpow_add Vp]
      congr 1
      norm_num
    dsimp only [S₀]
    linear_combination ex
  have core : J=B*(h*V)*V^2+(2+12*macroFlankKernelCap)*Q := rfl
  change _≤(Cw*B+(C*Cl)^2)*V^(3-2/24000:ℝ)+
    (Cw*(2+12*macroFlankKernelCap)+C*Cq*Cd)*(V/r)*Q
  apply R.trans_eq
  have cur : L^2/(4*μ)=(C*Cl)^2*(V*S₀^2/4) := by
    dsimp only [L,μ]
    field_simp [rp.ne',Vp.ne']
  rw [core,cur,exS]
  simp only [←hv]
  dsimp only [μ]
  field_simp [rp.ne']
  ring


end KS.Stability
