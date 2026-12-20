import KS.Stability.PhysicalSpace.TubeTestFamily
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- One compact cutoff, its three actual derivatives, and two absolute
derivative bounds independent of all walls, times and receivers. -/
theorem joint_wall_unit_cut :
    ∃ (ψ : Fin 4 → C(ℝ,ℝ)) (B₁ B₂ : ℝ),0≤B₁ ∧ 0≤B₂ ∧
      (∀ i : Fin 3,∀ x,HasDerivAt (ψ i.castSucc) (ψ i.succ x) x) ∧
      (∀ i z,2 < |z| → ψ i z=0) ∧ (∀ z,|z|≤1 → ψ 0 z=1) ∧
      (∀ z,|z|<1 → ψ 1 z=0 ∧ ψ 2 z=0) ∧
      (∀ z,|ψ 1 z|≤B₁) ∧ (∀ z,|ψ 2 z|≤B₂) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let ψ := fun i : Fin 4 => (⟨iteratedDeriv i.val (χ : ℝ → ℝ),
    (χ.contDiff : ContDiff ℝ i.val (χ : ℝ → ℝ)).continuous_iteratedDeriv _ le_rfl⟩ : C(ℝ,ℝ))
  have vanish (i : Fin 4) (x : ℝ) (hx : 2 < |x|) : ψ i x=0 := by
    have H : (χ : ℝ → ℝ)=ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
      exact χ.zero_of_le_dist (by simpa only [Real.dist_eq,sub_zero] using hy.le)
    exact (H.iteratedDeriv_eq i.val).trans iteratedDeriv_fun_const_zero
  have bound (i : Fin 4) : ∃ B : ℝ,0≤B ∧ ∀ z,|ψ i z|≤B := by
    obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-2:ℝ)) (b := 2)).exists_bound_of_continuousOn (ψ i).continuous.continuousOn
    refine ⟨max C 0,le_max_right ..,fun z => ?_⟩
    by_cases hz : |z|≤2
    · exact (hC z (abs_le.mp hz)).trans (le_max_left ..)
    · rw [vanish i z (lt_of_not_ge hz),abs_zero]; exact le_max_right ..
  obtain ⟨B,hB,bnd⟩ := bound 1
  obtain ⟨C,hC,cnd⟩ := bound 2
  refine ⟨ψ,B,C,hB,hC,?_,vanish,?_,?_,bnd,cnd⟩
  · intro i x
    have H := ((χ.contDiff : ContDiff ℝ (i.val+1 : ℕ) (χ : ℝ → ℝ)).differentiable_iteratedDeriv' i.val x).hasDerivAt
    change HasDerivAt (iteratedDeriv i.val (χ : ℝ → ℝ)) (iteratedDeriv (i.val+1) χ x) x
    simpa only [iteratedDeriv_succ] using H
  · intro z hz
    change iteratedDeriv 0 (χ : ℝ → ℝ) z=1
    rw [iteratedDeriv_zero]
    exact χ.one_of_mem_closedBall (by simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero] using hz)
  · intro z hz
    have H : (χ : ℝ → ℝ)=ᶠ[𝓝 z] (fun _ => 1) := χ.eventuallyEq_one_of_mem_ball
      (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hz)
    change iteratedDeriv 1 (χ : ℝ → ℝ) z=0 ∧ iteratedDeriv 2 (χ : ℝ → ℝ) z=0
    constructor
    · simpa only [iteratedDeriv_const,ite_eq_right (by decide : (1:ℕ)≠0)] using H.iteratedDeriv_eq 1
    · simpa only [iteratedDeriv_const,ite_eq_right (by decide : (2:ℕ)≠0)] using H.iteratedDeriv_eq 2
end KS.Stability
