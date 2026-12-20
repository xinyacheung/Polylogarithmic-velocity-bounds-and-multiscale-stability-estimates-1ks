import KS.Stability.Localization.JointHeightVelocityCompactness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
open Set Filter MeasureTheory
open scoped Topology
namespace KS.Stability
/-- At one good time the true differentiable heights and spatial fourth
error identify the entire limit primitive; additive gauges cancel. -/
theorem local_height_slice_primitive {a b : ℝ} (ab : a≤b) (H U : ℕ→ℝ→ℝ)
    (F w : ℝ→ℝ) (g : ℕ→ℝ)
    (height : ∀ x∈Icc a b,Tendsto (fun n => H n x-g n) atTop (𝓝 (F x)))
    (primitive : ∀ n x,x∈Icc a b → (∫ y in a..x,U n y)=H n x-H n a)
    (ui : ∀ n,IntervalIntegrable (U n) volume a b) (wi : IntervalIntegrable w volume a b)
    (ei : ∀ n,IntervalIntegrable (fun y => (U n y-w y)^4) volume a b)
    (lim : Tendsto (fun n => ∫ y in a..b,(U n y-w y)^4) atTop (𝓝 0)) :
    ∀ x∈Icc a b,(∫ y in a..x,w y)=F x-F a := by
  intro x hx
  let I := ∫ y in a..x,w y
  have E := ((height x hx).sub (height a ⟨le_rfl,ab⟩)).sub (tendsto_const_nhds (x:=I) (f:=atTop (α:=ℕ)))
  have diff : Tendsto (fun n => |(H n x-H n a)-I|) atTop (𝓝 |(F x-F a)-I|) := by
    simpa only [sub_sub_sub_cancel_right] using E.abs
  have sub : uIoc a x⊆uIoc a b := by rw [uIoc_of_le hx.1,uIoc_of_le ab]; exact Ioc_subset_Ioc le_rfl hx.2
  have bound (δ : ℝ) (dp : 0<δ) : |(F x-F a)-I|≤(x-a)*δ := by
    have comp (n : ℕ) : |(H n x-H n a)-I| ≤ (x-a)*δ+(δ^3)⁻¹*(∫ y in a..b,(U n y-w y)^4) := by
      have iu := (ui n).mono_set' sub
      have iw := wi.mono_set' sub
      have ie := (ei n).mono_set' sub
      change |(H n x-H n a)-(∫ y in a..x,w y)|≤_
      rw [←primitive n x hx,←intervalIntegral.integral_sub iu iw]
      have m := intervalIntegral.integral_mono_on (μ:=volume) (f:=fun y => |U n y-w y|) (g:=fun y => δ+(δ^3)⁻¹*(U n y-w y)^4)
        hx.1 (iu.sub iw).abs (intervalIntegrable_const.add (ie.const_mul _)) (by
          intro y _
          let z := |U n y-w y|
          have zp : 0≤z := abs_nonneg _
          have square : z^4=(U n y-w y)^4 := by dsimp only [z]; rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs,←pow_mul]
          by_cases small : z≤δ
          · have nz := mul_nonneg (inv_nonneg.mpr (pow_nonneg dp.le 3)) (pow_nonneg zp 4)
            rw [←square]; linarith only [small,nz]
          · have d3 := pow_le_pow_left₀ dp.le (le_of_not_ge small) 3
            have d4 : z*δ^3≤z^4 := by nlinarith only [mul_le_mul_of_nonneg_left d3 zp]
            have hi := (le_div_iff₀ (pow_pos dp 3)).mpr d4
            rw [←square,←div_eq_inv_mul]; linarith only [hi,dp])
      rw [intervalIntegral.integral_add intervalIntegrable_const (ie.const_mul _),intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul] at m
      have grow := intervalIntegral.integral_mono_interval (f:=fun y => (U n y-w y)^4) le_rfl hx.1 hx.2
        (Eventually.of_forall (fun y => by positivity)) (ei n)
      exact (intervalIntegral.abs_integral_le_integral_abs hx.1).trans (m.trans (add_le_add_right (mul_le_mul_of_nonneg_left grow (inv_nonneg.mpr (pow_nonneg dp.le 3))) _))
    have rhs : Tendsto (fun n => (x-a)*δ+(δ^3)⁻¹*(∫ y in a..b,(U n y-w y)^4)) atTop (𝓝 ((x-a)*δ)) := by
      simpa using (lim.const_mul ((δ^3)⁻¹)).const_add ((x-a)*δ)
    exact le_of_tendsto_of_tendsto' diff rhs comp
  have zero : |(F x-F a)-I|≤0 := by
    by_contra! pos
    let δ := |(F x-F a)-I|/(2*(1+(x-a)))
    have den : 0<2*(1+(x-a)) := by linarith only [hx.1]
    have dp : 0<δ := div_pos pos den
    have eq : δ*(2*(1+(x-a)))=|(F x-F a)-I| := div_mul_cancel₀ _ den.ne'
    nlinarith only [bound δ dp,eq,dp,mul_nonneg dp.le (sub_nonneg.mpr hx.1)]
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp zero)).symm
end KS.Stability
