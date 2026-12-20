import KS.Stability.Estimates.RoughCompensationAC

open Set Filter MeasureTheory
open scoped ENNReal
namespace KS.Stability

/-- Uniform in the spatial endpoint, including nonsmooth square-integrable
inputs. This controls the boundary term against a Schwartz test at infinity. -/
theorem rough_compensation_pointwise (d : ℝ) (hd : 0 ≤ d) (z : ℝ → ℝ)
    (hz : MemLp z 2 volume) (x : ℝ) :
    |translatedCompensatedPrimitive d z x| ≤ Real.sqrt (∫ y, (z y)^2)*Real.sqrt d := by
  let μ := volume.restrict (Ioc (x-d) x)
  have hz' : MemLp (fun y => |z y|) 2 μ := hz.norm.restrict _
  have hm : μ.real univ = d := by simp [μ,measureReal_def,Real.volume_Ioc,hd]
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioc])
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (f := fun y => |z y|) (g := fun _ => (1:ℝ))
    (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ => zero_le_one)
    (by simpa using hz') (by simpa using memLp_const (μ := μ) (p := (2:ℝ≥0∞)) (1:ℝ))
  simp only [mul_one,integral_const,smul_eq_mul,hm,← Real.sqrt_eq_rpow,
    Real.rpow_two,sq_abs,one_pow] at H
  rw [translatedCompensatedPrimitive,intervalIntegral.integral_of_le (sub_le_self x hd)]
  apply (abs_integral_le_integral_abs (μ := μ) (f := z)).trans (H.trans _)
  apply mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt _) (Real.sqrt_nonneg d)
  exact setIntegral_le_integral (memLp_two_iff_integrable_sq hz.aestronglyMeasurable |>.mp hz)
    (Eventually.of_forall fun _ => sq_nonneg _)

end KS.Stability
