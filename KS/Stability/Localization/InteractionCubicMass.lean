import KS.Stability.Localization.FourthMollification
import KS.Stability.Estimates.ShellTimeCauchy
open Set MeasureTheory Filter
namespace KS.Stability
/-- Uniform amplitude of the translated spatial mean and the genuine
space-time fourth increment pay the cubic on the same receiving set. -/
theorem local_interaction_cubic_mass {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (u m : Z→ℝ) {M : ℝ} (mp : 0≤M) (am : ∀ᵐ z ∂μ,|m z|≤M)
    (iu : MemLp u 2 μ) (iv : MemLp (fun z => (u z-m z)^2) 2 μ)
    (ic : Integrable (fun z => |u z|^3) μ) :
    (∫ z,|u z|^3 ∂μ)≤2*M*(∫ z,(u z)^2 ∂μ)+4*Real.sqrt (∫ z,(u z)^2 ∂μ)*Real.sqrt (∫ z,(u z-m z)^4 ∂μ) := by
  let f := fun z => |u z|
  let g := fun z => (u z-m z)^2
  have hf : MemLp f 2 μ := iu.norm
  have hg : MemLp g 2 μ := iv
  have pair : Integrable (fun z => f z*g z) μ := memLp_one_iff_integrable.mp (hf.fun_mul (r:=1) hg)
  have square : Integrable (fun z => (u z)^2) μ := (memLp_two_iff_integrable_sq iu.aestronglyMeasurable).mp iu
  have point : ∀ᵐ z ∂μ,|u z|^3≤(2*M)*(u z)^2+4*(f z*g z) := by
    filter_upwards [am] with z hz
    dsimp only [f,g]
    have p := abs_nonneg (u z)
    have h := abs_nonneg (u z-m z)
    have tri : |u z|≤|u z-m z|+M := by
      have A := (abs_add_le (u z-m z) (m z)).trans (add_le_add le_rfl hz)
      rwa [sub_add_cancel] at A
    have cube : |u z|^3=|u z| *(u z)^2 := by rw [←sq_abs (u z)]; ring
    rw [cube]
    by_cases small : |u z|≤2*M
    · nlinarith only [mul_le_mul_of_nonneg_right small (sq_nonneg (u z)),mul_nonneg p (sq_nonneg (u z-m z))]
    · have lo : |u z|≤2*|u z-m z| := by linarith only [tri,lt_of_not_ge small]
      have P := pow_le_pow_left₀ p lo 2
      have E := mul_le_mul_of_nonneg_left P p
      simp only [mul_pow,sq_abs] at E
      nlinarith only [E,mul_nonneg mp (sq_nonneg (u z))]
  have cost := integral_mono_ae ic ((square.const_mul (2*M)).add (pair.const_mul 4)) point
  change (∫ z,|u z|^3 ∂μ)≤∫ z,(2*M)*(u z)^2+4*(f z*g z) ∂μ at cost
  rw [integral_add (square.const_mul _) (pair.const_mul _),integral_const_mul,integral_const_mul] at cost
  have hc := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) Real.HolderConjugate.two_two
    (Eventually.of_forall (fun z => abs_nonneg (u z))) (Eventually.of_forall (fun z => sq_nonneg (u z-m z)))
    (by simpa [f] using hf) (by simpa [g] using hg)
  have C : (∫ z,f z*g z ∂μ)≤Real.sqrt (∫ z,(u z)^2 ∂μ)*Real.sqrt (∫ z,(u z-m z)^4 ∂μ) := by
    simpa [f,g,Real.sqrt_eq_rpow,←pow_mul] using hc
  linarith only [cost,C]
end KS.Stability