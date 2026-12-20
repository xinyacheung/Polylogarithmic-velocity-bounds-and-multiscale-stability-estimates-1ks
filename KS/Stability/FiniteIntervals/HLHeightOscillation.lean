import KS.Stability.FiniteIntervals.HLPhysicalShallowQuarter
open Set
namespace KS.Stability
/-- Convert the scale-uniform fourth-root decay of the short interval
slope into the precise 19/25 height-oscillation exponent on an old-unit box. -/
theorem finite_HL_height_oscillation {F : ℝ → ℝ} {a b L p A M : ℝ}
    (hL : 1≤L) (width : b-a≤L) (hA : 0≤A) (hM : 0≤M)
    (tiny : ∀ x∈Icc a b,∀ y∈Icc a b,0<y-x → y-x≤1 →
      |(F y-F x)-p*(y-x)|≤M*(y-x))
    (large : ∀ x∈Icc a b,∀ y∈Icc a b,1≤y-x →
      |(F y-F x)/(y-x)-p|≤A*((y-x)^(-(1/4:ℝ))+L^(-(6/25:ℝ)))) :
    ∀ x∈Icc a b,∀ y∈Icc a b,
      |(F y-F x)-p*(y-x)|≤max M (2*A)*L^(19/25:ℝ) := by
  have lp : 0<L := zero_lt_one.trans_le hL
  have Lpow : 1≤L^(19/25:ℝ) := Real.one_le_rpow hL (by norm_num)
  have f (x : ℝ) (hx : x∈Icc a b) (y : ℝ) (hy : y∈Icc a b) (lt : x<y) :
      |(F y-F x)-p*(y-x)|≤max M (2*A)*L^(19/25:ℝ) := by
    let d := y-x
    have dp : 0<d := sub_pos.mpr lt
    have dL : d≤L := by dsimp [d]; linarith only [hx.1,hy.2,width]
    rcases le_total d 1 with small|big
    · have h := tiny x hx y hy dp small
      have m := (mul_le_of_le_one_right hM small).trans (le_max_left M (2*A))
      exact h.trans (m.trans (le_mul_of_one_le_right (hM.trans (le_max_left ..)) Lpow))
    have step := mul_le_mul_of_nonneg_right (large x hx y hy big) dp.le
    have eval : (F y-F x)/(y-x)*(y-x)=F y-F x := div_mul_cancel₀ _ dp.ne'
    have val : |(F y-F x)/(y-x)-p| * (y-x)=|(F y-F x)-p*(y-x)| := by
      calc
        _ = |(F y-F x)/(y-x)-p| * |y-x| := by rw [abs_of_pos dp]
        _ = _ := by rw [←abs_mul,sub_mul,eval]
    rw [val] at step
    have dcalc : d^(-(1/4:ℝ))*d=d^(3/4:ℝ) := by
      rw [←Real.rpow_add_one dp.ne']; norm_num
    have lcalc : L^(-(6/25:ℝ))*L=L^(19/25:ℝ) := by
      rw [←Real.rpow_add_one lp.ne']; norm_num
    have dpart := (Real.rpow_le_rpow dp.le dL (by norm_num : (0:ℝ)≤3/4)).trans
      (Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (3/4:ℝ)≤19/25))
    have lpart := mul_le_mul_of_nonneg_left dL (Real.rpow_nonneg lp.le (-(6/25:ℝ)))
    rw [lcalc] at lpart
    change _≤A*(d^(-(1/4:ℝ))+L^(-(6/25:ℝ)))*d at step
    rw [mul_assoc,add_mul,dcalc] at step
    apply step.trans
    have sum := mul_le_mul_of_nonneg_left (add_le_add dpart lpart) hA
    have coeff := mul_le_mul_of_nonneg_right (le_max_right M (2*A)) (zero_le_one.trans Lpow)
    linarith only [sum,coeff]
  intro x hx y hy
  rcases lt_trichotomy x y with h|rfl|h
  · exact f x hx y hy h
  · simp only [sub_self,mul_zero,abs_zero]
    exact mul_nonneg (hM.trans (le_max_left ..)) (zero_le_one.trans Lpow)
  · have eq : (F y-F x)-p*(y-x) = -((F x-F y)-p*(x-y)) := by ring
    rw [eq,abs_neg]
    exact f y hy x hx h
end KS.Stability
