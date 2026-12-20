import KS.Stability.FiniteIntervals.HLFirstUnitMass
open Set MeasureTheory
namespace KS.Stability
/-- A terminal old-unit Lipschitz bound and its true final small mass
already give a cubic pointwise estimate, with no smoothing in new units. -/
theorem finite_HL_reentry_small_mass_point {v : ℝ→ℝ} {B J m : ℝ}
    (b1 : 1≤B) (j1 : 1≤J) (cap : |v 0|≤2)
    (lip : ∀ x∈Icc (-1:ℝ) 1, |v x-v 0|≤J*|x|)
    (int : IntervalIntegrable (fun x => (v x)^2) volume (-B) B)
    (mass : (∫ x in -B..B,(v x)^2)≤m) :
    |v 0|^3≤4*J*m := by
  let a := |v 0|
  let e := a/(2*J)
  have ap : 0≤a := abs_nonneg _
  have jp := zero_lt_one.trans_le j1
  have ep : 0≤e := div_nonneg ap (by positivity)
  have e1 : e≤1 := (div_le_iff₀ (by positivity : 0<2*J)).mpr (by dsimp only [a]; linarith only [cap,j1])
  have eB := e1.trans b1
  have twice : 2*J*e=a := by dsimp only [e]; field_simp [jp.ne']
  have ee : -e≤e := by linarith only [ep]
  have sub : uIoc (-e) e⊆uIoc (-B) B := by rw [uIoc_of_le ee,uIoc_of_le (by linarith only [eB,ep])]; exact Ioc_subset_Ioc (neg_le_neg eB) eB
  have narrow := intervalIntegral.integral_mono_on (μ:=volume) (f:=fun _ : ℝ => (a/2)^2) (g:=fun x => (v x)^2)
    ee intervalIntegrable_const (int.mono_set' sub) (by
      intro x hx
      have absx := abs_le.mpr hx
      have cost := lip x ⟨(neg_le_neg e1).trans hx.1,hx.2.trans e1⟩
      have triangle := abs_add_le (v x) (-(v x-v 0))
      rw [show v x+ -(v x-v 0)=v 0 by ring,abs_neg] at triangle
      have bound : a/2≤|v x| := by dsimp only [a] at *; linarith only [cost,triangle,twice,mul_le_mul_of_nonneg_left absx jp.le]
      simpa only [sq_abs] using pow_le_pow_left₀ (div_nonneg ap (by norm_num)) bound 2)
  rw [intervalIntegral.integral_const,smul_eq_mul] at narrow
  have full := intervalIntegral.integral_mono_interval (μ:=volume) (f:=fun x => (v x)^2) (neg_le_neg eB) ee eB
    (Filter.Eventually.of_forall (fun x => sq_nonneg (v x))) int
  have paid := mul_le_mul_of_nonneg_left (narrow.trans (full.trans mass)) (show 0≤4*J by positivity)
  change a^3≤4*J*m
  nlinarith only [paid,congrArg (fun z : ℝ => z*a^2) twice]
end KS.Stability
