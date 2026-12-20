import KS.Stability.SeparatedScales.ForwardPhasePhysicalKernel
open Set MeasureTheory Filter
namespace KS.Stability.ForwardPhase

theorem W6_meas (ζ:ℂ) : Measurable (W6 ζ):=by
  apply Complex.continuous_re.measurable.comp
  unfold sixV
  induction modes with
  | nil=>exact measurable_const
  | cons h t ih=>exact (measurable_const.mul (by unfold ex;fun_prop)).add ih

theorem W6_abs_moment (ζ:ℂ) (j:ℕ):IntegrableOn (fun x=>|W6 ζ x| *x^j) (Ioi 0):=by
  have H:IntegrableOn (fun x=>W6 ζ x*x^j) (Ioi 0):=by simpa only [sub_zero,W6] using (six_tail_moment ζ 0 j).1
  apply H.norm.congr
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with x hx
  change 0<x at hx
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hx.le j)]

theorem W6_weight (ζ:ℂ):IntegrableOn (fun x=>|W6 ζ x| *(1+x)^3) (Ioi 0):=by
  have I:=(((W6_abs_moment ζ 0).add ((W6_abs_moment ζ 1).const_mul 3)).add ((W6_abs_moment ζ 2).const_mul 3)).add (W6_abs_moment ζ 3)
  apply I.congr;filter_upwards with x
  change _+3*(|W6 ζ x| *x^2)+|W6 ζ x| *x^3=_
  dsimp;ring

theorem W6_compact_product (ζ:ℂ) (f:ℝ→ℝ) (cf:Continuous f) (hf:HasCompactSupport f):
    IntegrableOn (fun x=>W6 ζ x*(f x-f 0)^2) (Ioi 0):=by
  obtain ⟨B,hB⟩:=cf.norm.bddAbove_range_of_hasCompactSupport hf.norm
  have cap (x:ℝ):|f x|≤B:=hB (mem_range_self x)
  have I:IntegrableOn (fun x=>|W6 ζ x|) (Ioi 0):=by simpa using W6_abs_moment ζ 0
  apply (I.const_mul ((2*B)^2)).mono' ((W6_meas ζ).mul ((cf.measurable.sub measurable_const).pow_const 2)).aestronglyMeasurable
  filter_upwards with x
  have A:|f x-f 0|≤2*B:=(abs_sub _ _).trans (by linarith [cap x,cap 0])
  change ‖W6 ζ x*(f x-f 0)^2‖≤(2*B)^2*|W6 ζ x|
  rw [Real.norm_eq_abs,abs_mul,abs_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) A 2) (abs_nonneg _)
end KS.Stability.ForwardPhase
