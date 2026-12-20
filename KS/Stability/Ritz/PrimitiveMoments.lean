import KS.Stability.Ritz.HalflineJets
import KS.Stability.Estimates.ReferenceCoreFreeTraces
open Set MeasureTheory
namespace KS.Stability
/-- The two curvature kernels have the sharp polynomial moment orders
needed in signed Fubini: x and x³ against the total half-line L² mass. -/
theorem shock_ritz_primitive_moments (g : ℝ→ℝ) {x : ℝ} (xp : 0≤x)
    (localg : IntervalIntegrable g volume 0 x) (mass : IntegrableOn (fun s=>(g s)^2) (Ioi 0)) :
    let E:=∫ s in Ioi (0:ℝ),(g s)^2
    (∫ s,|ritzStep x s*g s| ∂ritzHalfMeasure)^2≤x*E ∧
      (∫ s,|ritzRamp x s*g s| ∂ritzHalfMeasure)^2≤x^3*E := by
  intro E
  have sub : Ioc (0:ℝ) x⊆Ioi 0:=fun _ h=>h.1
  have P (h : ℝ→ℝ) :
      (∫ s,(Ioc 0 x).indicator h s ∂ritzHalfMeasure)=∫ s in (0:ℝ)..x,h s:=by
    rw [ritzHalfMeasure,integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr sub,intervalIntegral.integral_of_le xp]
  have i2:=(intervalIntegrable_iff_integrableOn_Ioc_of_le xp).mpr (mass.mono_set sub)
  have bound:=reference_interval_l1_sq g xp localg i2
  rw [sub_zero] at bound
  have portion : (∫ s in (0:ℝ)..x,(g s)^2)≤E:=by
    rw [intervalIntegral.integral_of_le xp];exact setIntegral_mono_set mass (Filter.Eventually.of_forall (fun _=>sq_nonneg _)) (Filter.Eventually.of_forall sub)
  have cs:=bound.trans (mul_le_mul_of_nonneg_left portion xp)
  have S : (fun s=>|ritzStep x s*g s|)=(Ioc 0 x).indicator (fun s=>|g s|):=by
    funext s;by_cases m : s∈Ioc 0 x <;> simp [ritzStep,m]
  have R : (fun s=>|ritzRamp x s*g s|)=(Ioc 0 x).indicator (fun s=>(x-s)*|g s|):=by
    funext s;by_cases m : s∈Ioc 0 x
    · simp [ritzRamp,m,abs_mul,abs_of_nonneg (sub_nonneg.mpr m.2)]
    · simp [ritzRamp,m]
  rw [S,R,P,P]
  refine ⟨cs,?_⟩
  have lin : Continuous (fun s:ℝ=>x-s):=continuous_const.sub continuous_id
  have up : (∫ s in (0:ℝ)..x,(x-s)*|g s|)≤x*∫ s in (0:ℝ)..x,|g s|:=by
    rw [←intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on xp (localg.abs.continuousOn_mul lin.continuousOn) (localg.abs.const_mul _)
      (fun s hs=>mul_le_mul_of_nonneg_right (sub_le_self _ hs.1) (abs_nonneg _))
  have pos : 0≤∫ s in (0:ℝ)..x,(x-s)*|g s|:=intervalIntegral.integral_nonneg xp (fun s hs=>mul_nonneg (sub_nonneg.mpr hs.2) (abs_nonneg _))
  have sq:=pow_le_pow_left₀ pos up 2
  rw [mul_pow] at sq
  nlinarith only [sq,mul_le_mul_of_nonneg_left cs (sq_nonneg x)]
end KS.Stability