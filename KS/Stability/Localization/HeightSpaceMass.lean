import KS.Stability.Localization.PhysicalPotentialTimeFaces
import KS.Stability.Estimates.ShellTimeCauchy
open Set MeasureTheory SchwartzMap Filter
namespace KS.Stability
/-- The spatial modulus of the same physical height uses only the
mass on the unit receiver at the actual time in question. -/
theorem local_height_space_mass (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p epoch x₀ r L t : ℝ) (lp : 0<L) (pos : 0<epoch+r^4*(L*t)) :
    let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L t
    let H := finiteProtectedHLSlowHeight φ hφ p epoch x₀ r L t
    ∀ x∈Icc (-1:ℝ) 1,∀ y∈Icc (-1:ℝ) 1,
      |H x-H y|≤Real.sqrt |x-y| *Real.sqrt (∫ z in (-1:ℝ)..1,(U z)^2) := by
  intro U H
  have cu : Continuous U := (finiteProtectedHLSlowVelocity_space_smooth φ hφ (p:=p) (x₀:=x₀) pos).continuous
  have D (x : ℝ) : HasDerivAt H (U x) x := hasDerivAt_finiteProtectedHLSlowHeight_space φ hφ lp pos x
  have ord (x y : ℝ) (xl : -1≤x) (yh : y≤1) (xy : x≤y) :
      |H y-H x|≤Real.sqrt (y-x)*Real.sqrt (∫ z in (-1:ℝ)..1,(U z)^2) := by
    let μ := volume.restrict (Ioc x y)
    have mem (f : ℝ→ℝ) (cf : Continuous f) : MemLp f 2 μ :=
      (memLp_two_iff_integrable_sq cf.aestronglyMeasurable).mpr
        (((cf.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
    have hh := shell_time_cauchy μ U (fun _ => 1) (fun z => |U z|) 1 zero_le_one
      (cu.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
      (mem _ continuous_const) (mem _ cu.abs) (Eventually.of_forall fun _ => zero_le_one)
      (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ => by simp)
    have pay := intervalIntegral.integral_mono_interval (μ:=volume) (f:=fun z => (U z)^2)
      xl xy yh (Eventually.of_forall fun _ => sq_nonneg _) ((cu.pow 2).intervalIntegrable _ _)
    have first : (∫ z in x..y,(1:ℝ))=y-x := by simp
    rw [←intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => D z) (cu.intervalIntegrable x y)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt pay) (Real.sqrt_nonneg (y-x)))
    simpa only [one_pow,one_mul,sq_abs,←intervalIntegral.integral_of_le xy,first,μ] using hh
  intro x hx y hy
  rcases le_total y x with h|h
  · simpa only [abs_of_nonneg (sub_nonneg.mpr h)] using ord y x hy.1 hx.2 h
  · rw [abs_sub_comm (H x),abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr h)]
    exact ord x y hx.1 hy.2 h
end KS.Stability