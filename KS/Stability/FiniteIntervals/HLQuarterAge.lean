import KS.Stability.FiniteIntervals.HLDyadicErrorSum
open Set
namespace KS.Stability
/-- Quarter-power slack permits a log-free scale price. The physical
source price is evaluated at a concrete duration in the old units. -/
theorem finite_HL_quarter_age (R ε : ℝ) (hR : 1≤R) (he : 0<ε) :
    let a := min (R^5) (R^4/ε)
    0<a ∧ a≤R^4/ε ∧
    R^4/a≤1/R+ε ∧ Real.sqrt (a*Real.log (2+a))/R^4≤4/R ∧ ε^2*a/R^4≤ε := by
  intro a
  have rp : 0<R := zero_lt_one.trans_le hR
  have ap : 0<a := lt_min (by positivity) (by positivity)
  have f : a≤R^5 := min_le_left .. 
  have e : a≤R^4/ε := min_le_right ..
  have r5 : 1≤R^5 := one_le_pow₀ hR
  have big : 2+a≤(2*R)^5 := by nlinarith only [f,r5]
  have lg := Real.log_le_log (by positivity : 0<2+a) big
  rw [Real.log_pow] at lg
  norm_num only [Nat.cast_ofNat] at lg
  have lp : Real.log (2+a)≤10*R := by
    have z := Real.log_le_sub_one_of_pos (show 0<2*R by positivity)
    linarith only [lg,z]
  have geo : Real.sqrt (a*Real.log (2+a))≤4*R^3 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    calc
      _ ≤ a*(10*R) := mul_le_mul_of_nonneg_left lp ap.le
      _ ≤ R^5*(10*R) := mul_le_mul_of_nonneg_right f (by positivity)
      _ ≤ _ := by nlinarith only [pow_nonneg rp.le 6]
  refine ⟨ap,e,?_,?_,?_⟩
  · rcases le_total (R^5) (R^4/ε) with h|h
    · change R^4/min _ _≤_
      rw [min_eq_left h,show R^4/R^5=1/R by field_simp]
      linarith
    · change R^4/min _ _≤_
      rw [min_eq_right h,show R^4/(R^4/ε)=ε by field_simp]
      linarith only [show 0≤1/R by positivity]
  · have c := div_le_div_of_nonneg_right geo (pow_nonneg rp.le 4)
    convert c using 1
    field_simp
  · apply (div_le_iff₀ (pow_pos rp 4)).mpr
    have u := (le_div_iff₀ he).mp e
    nlinarith only [mul_le_mul_of_nonneg_right u he.le]
/-- Rescale the actual physical adjacent cost after evaluating the central
lower error on the chosen natural age. -/
theorem finite_HL_quarter_price (ρ R ε A C e : ℝ)
    (hρ : 0<ρ) (hR : 1≤R) (he : 0<ε) (hA : 0≤A) (hC : 0≤C) :
    let a := min (R^5) (R^4/ε)
    let d := ρ*R^4
    let Δ := ρ^4*a
    ρ^2*e≤A*(Real.sqrt (a*Real.log (2+a))+ε^2*a) →
    ρ^3*(d/Δ+2*(e+C*Real.sqrt Δ/ρ^4)/d)≤
      (1+8*A+2*C)/R+(1+2*A)*ε := by
  intro a d Δ low
  obtain ⟨ap,_,dur,lg,anti⟩ := finite_HL_quarter_age R ε hR he
  have rp : 0<R := zero_lt_one.trans_le hR
  change 0<a at ap
  have root : Real.sqrt a≤R^3 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    have f : a≤R^5 := min_le_left .. 
    nlinarith only [f,mul_nonneg (pow_nonneg rp.le 5) (sub_nonneg.mpr hR)]
  have g : Real.sqrt a/R^4≤1/R := by
    apply (div_le_div_iff₀ (pow_pos rp 4) rp).mpr
    nlinarith only [mul_le_mul_of_nonneg_right root rp.le]
  have sq : Real.sqrt Δ=ρ^2*Real.sqrt a := by
    dsimp [Δ]; rw [Real.sqrt_mul (pow_nonneg hρ.le _),show ρ^4=(ρ^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
  have eq : ρ^3*(d/Δ+2*(e+C*Real.sqrt Δ/ρ^4)/d)=
      R^4/a+2*(ρ^2*e/R^4+C*(Real.sqrt a/R^4)) := by
    rw [sq]; dsimp [d,Δ]; field_simp [rp.ne',hρ.ne',ap.ne']
  rw [eq]
  have lower := div_le_div_of_nonneg_right low (pow_nonneg rp.le 4)
  have rearr : A*(Real.sqrt (a*Real.log (2+a))+ε^2*a)/R^4=
      A*(Real.sqrt (a*Real.log (2+a))/R^4+ε^2*a/R^4) := by ring
  rw [rearr] at lower
  have last : (1+8*A+2*C)/R+(1+2*A)*ε=
      (1/R+ε)+2*(A*(4/R+ε)+C*(1/R)) := by ring
  rw [last]
  linarith only [dur,lower,mul_le_mul_of_nonneg_left (add_le_add lg anti) hA,
    mul_le_mul_of_nonneg_left g hC]

end KS.Stability
