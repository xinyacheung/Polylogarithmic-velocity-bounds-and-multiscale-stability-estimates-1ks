import KS.Stability.Clamped.CombinationRep
open Set MeasureTheory
open scoped NNReal ContDiff
namespace KS.Stability

/-- Two integrations by parts across the entire cell, with unrestricted
test traces. This is the second derivative identity for zero extension. -/
theorem clamped_zero_extension_pair (f g : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (f0 : f 0=0) (f1 : f 1=0) (df0 : deriv f 0=0) (df1 : deriv f 1=0) :
    (∫ y in (0:ℝ)..1,iteratedDeriv 2 f y*g y) = ∫ y in (0:ℝ)..1,f y*iteratedDeriv 2 g y := by
  let F := fun y => deriv f y*g y-f y*deriv g y
  let a := fun y => iteratedDeriv 2 f y*g y
  let b := fun y => f y*iteratedDeriv 2 g y
  have ha : Continuous a := (hf.continuous_iteratedDeriv' 2).mul hg.continuous
  have hb : Continuous b := hf.continuous.mul (hg.continuous_iteratedDeriv' 2)
  have D (y : ℝ) : HasDerivAt F (a y-b y) y := by
    have d1 := (hf.differentiable (by decide) y).hasDerivAt
    have d2 := (hg.differentiable (by decide) y).hasDerivAt
    have a1 : HasDerivAt (deriv f) (iteratedDeriv 2 f y) y := by
      simpa [iteratedDeriv_succ] using (hf.differentiable_deriv_two y).hasDerivAt
    have a2 : HasDerivAt (deriv g) (iteratedDeriv 2 g y) y := by
      simpa [iteratedDeriv_succ] using (hg.differentiable_deriv_two y).hasDerivAt
    convert (a1.mul d2).sub (d1.mul a2) using 1
    dsimp [a,b]; ring
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1) (fun y _ => D y)
    ((ha.sub hb).intervalIntegrable (μ := volume) 0 1)
  change (∫ y in (0:ℝ)..1,a y-b y)=F 1-F 0 at H
  rw [intervalIntegral.integral_sub (ha.intervalIntegrable ..) (hb.intervalIntegrable ..)] at H
  simpa only [F,f0,f1,df0,df1,zero_mul,sub_self,sub_eq_zero] using H

theorem section_curvature_test {T : ℝ≥0} (P : PhysicalSection T)
    (t : TimeInterval T) (z x y : CellL2) (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hz : (z : ℝ → ℝ) =ᵐ[cellMeasure] fun y => ∑ i,P.X t.val i*iteratedDeriv 2 (P.b i) y)
    (hx : (x : ℝ → ℝ) =ᵐ[cellMeasure] g) (hy : (y : ℝ → ℝ) =ᵐ[cellMeasure] iteratedDeriv 2 g) :
    inner ℝ z x = inner ℝ (P.path t.val) y := by
  let f := fun u => ∑ i,P.X t.val i*P.b i u
  have HF : ClampedRep (P.path t.val) f := section_combination_rep P.z P.b P.rep (P.X t.val)
  have jets (u : ℝ) : iteratedDeriv 2 f u=∑ i,P.X t.val i*iteratedDeriv 2 (P.b i) u := by
    let b := fun i y => P.X t.val i*P.b i y
    have h i : ContDiff ℝ 2 (b i) := contDiff_const.mul (P.rep i).1
    change iteratedDeriv 2 (fun u => ∑ i,b i u) u = _
    rw [iteratedDeriv_fun_sum (fun i _ => (h i).contDiffAt)]
    exact Finset.sum_congr rfl fun i _ => iteratedDeriv_const_mul_field (n := 2) (x := u) _ _
  rw [cell_inner_from_reps hz.symm hx.symm,cell_inner_from_reps HF.2.2.2.2.2 hy.symm]
  simp_rw [← jets]
  exact clamped_zero_extension_pair f g HF.1 hg HF.2.1 HF.2.2.1 HF.2.2.2.1 HF.2.2.2.2.1

end KS.Stability