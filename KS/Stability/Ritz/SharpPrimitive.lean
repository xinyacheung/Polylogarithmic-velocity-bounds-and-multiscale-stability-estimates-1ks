import KS.Stability.Ritz.HalflineKernelData
import KS.Stability.Estimates.ShellTimeCauchy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open Set MeasureTheory Filter
namespace KS.Stability
/-- Exact L² row norms of the two continuous Volterra kernels. In
particular the finite-support tail has the script's x³/3 and x costs. -/
theorem shock_ritz_sharp_primitive (g : ℝ→ℝ) (gm : MemLp g 2 ritzHalfMeasure)
    {x : ℝ} (xp : 0≤x) :
    let μ:=ritzHalfMeasure
    let E:=∫ s,(g s)^2 ∂μ
    (∫ s,ritzRamp x s*g s ∂μ)^2≤(x^3/3)*E ∧
    (∫ s,ritzStep x s*g s ∂μ)^2≤x*E:=by
  intro μ E
  have E0 : 0≤E:=integral_nonneg (fun _=>sq_nonneg _)
  have region : Ioc (0:ℝ) x∩Ioi 0=Ioc 0 x:=inter_eq_left.mpr (fun _ m=>m.1)
  have row (F : ℝ→ℝ) (fc : Continuous F) :
      MemLp ((Ioc 0 x).indicator F) 2 μ ∧ (∫ s,((Ioc 0 x).indicator F s)^2 ∂μ)=∫ s in (0:ℝ)..x,(F s)^2:=by
    have ind : (fun s=>((Ioc 0 x).indicator F s)^2)=(Ioc 0 x).indicator (fun s=>(F s)^2):=by
      funext s;by_cases m:s∈Ioc (0:ℝ) x <;> simp [m]
    constructor
    · apply (memLp_two_iff_integrable_sq (fc.measurable.indicator measurableSet_Ioc).aestronglyMeasurable).mpr
      rw [ind];exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le xp).mp ((fc.pow 2).intervalIntegrable ..)).integrable_indicator measurableSet_Ioc).mono_measure Measure.restrict_le_self
    · dsimp only [μ];rw [ind,ritzHalfMeasure,integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,region,intervalIntegral.integral_of_le xp]
  have estimate (K : ℝ→ℝ) (km : MemLp K 2 μ) :
      (∫ s,K s*g s ∂μ)^2≤(∫ s,(K s)^2 ∂μ)*E:=by
    have cs:=shell_time_cauchy μ (fun s=>K s*g s) (fun s=>|K s|) (fun s=>|g s|) 1 zero_le_one
      (memLp_one_iff_integrable.mp (km.fun_mul (r:=1) gm)) km.norm gm.norm (Eventually.of_forall fun _=>abs_nonneg _)
      (Eventually.of_forall fun _=>abs_nonneg _) (Eventually.of_forall fun _=>by simp [abs_mul])
    simp only [one_mul,sq_abs] at cs
    have sq:=pow_le_pow_left₀ (abs_nonneg _) cs 2
    simpa only [sq_abs,mul_pow,Real.sq_sqrt (integral_nonneg (fun _=>sq_nonneg _))] using sq
  obtain ⟨rm,rs⟩:=row (fun s=>x-s) (continuous_const.sub continuous_id)
  obtain ⟨sm,ss⟩:=row (fun _=>(1:ℝ)) continuous_const
  have ident : (∫ s in (0:ℝ)..x,(x-s)^2)=x^3/3:=by
    have split : (fun s:ℝ=>(x-s)^2)=fun s=>x^2+(-2*x)*s+s^2:=by funext s;ring
    have i1 : IntervalIntegrable (fun s:ℝ=>s) volume 0 x:=continuous_id.intervalIntegrable ..
    have i2 : IntervalIntegrable (fun s:ℝ=>s^2) volume 0 x:=(continuous_id.pow 2).intervalIntegrable ..
    rw [split,intervalIntegral.integral_add (f:=fun s=>x^2+(-2*x)*s) (intervalIntegrable_const.add (i1.const_mul (-2*x))) i2,
      intervalIntegral.integral_add intervalIntegrable_const (i1.const_mul (-2*x)),intervalIntegral.integral_const_mul]
    simp only [intervalIntegral.integral_const,smul_eq_mul,sub_zero,integral_id,integral_pow];ring
  have R:=estimate (ritzRamp x) rm
  have S:=estimate (ritzStep x) sm
  dsimp only [ritzRamp] at R
  dsimp only [ritzStep] at S
  rw [rs,ident] at R
  rw [ss,intervalIntegral.integral_const] at S
  exact ⟨R,by simpa only [ritzStep,sub_zero,smul_eq_mul,one_pow,mul_one] using S⟩
end KS.Stability