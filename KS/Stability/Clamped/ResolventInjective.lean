import KS.Stability.Clamped.Resolvent
import KS.Stability.Clamped.TestsSeparate
open Set MeasureTheory
open scoped ContDiff
namespace KS.Stability

theorem green_on_clamped_test (g : ℝ → ℝ) (hg : ContDiff ℝ 4 g)
    (g0 : g 0=0) (g1 : g 1=0) (dg0 : deriv g 0=0) (dg1 : deriv g 1=0) (x : CellL2) :
    inner ℝ (cellResolvent x) (cellRestrict ⟨iteratedDeriv 4 g,hg.continuous_iteratedDeriv' 4⟩) =
      inner ℝ x (cellRestrict ⟨g,hg.continuous⟩) := by
  apply cell_restrict_dense.induction_on (p := fun x => inner ℝ (cellResolvent x)
    (cellRestrict ⟨iteratedDeriv 4 g,hg.continuous_iteratedDeriv' 4⟩) = inner ℝ x (cellRestrict ⟨g,hg.continuous⟩)) x ?_ ?_
  · apply isClosed_eq <;> fun_prop
  · intro f
    rw [resolvent_on_continuous,cell_inner_from_reps (green_jet_rep 0 _ f).symm (cell_restrict_ae _).symm,
      cell_inner_from_reps (cell_restrict_ae f).symm (cell_restrict_ae _).symm,iteratedDeriv_zero]
    obtain ⟨hF,f0,f1,df0,df1,h4⟩ := clamped_green_inverse f.continuous
    have H (q : ℝ → ℝ) (hq : ContDiff ℝ 4 q) : ContDiff ℝ 2 (iteratedDeriv 2 q) := by
      simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using (show ContDiff ℝ 2 (deriv (deriv q)) from hq.deriv'.deriv')
    have e (q : ℝ → ℝ) : iteratedDeriv 2 (iteratedDeriv 2 q)=iteratedDeriv 4 q := by
      simp only [iteratedDeriv_succ,iteratedDeriv_zero]
    have h1 := clamped_zero_extension_pair (cellGreen f) _ (hF.of_le (by decide)) (H g hg) f0 f1 df0 df1
    have h2 := clamped_zero_extension_pair g _ (hg.of_le (by decide)) (H _ hF) g0 g1 dg0 dg1
    rw [e] at h1 h2
    rw [h4] at h2
    change (∫ y in (0:ℝ)..1,cellGreen f y*iteratedDeriv 4 g y)=∫ y in (0:ℝ)..1,f y*g y
    rw [← h1]
    simpa only [mul_comm] using h2

theorem resolvent_injective (x : CellL2) (h : cellResolvent x=0) : x=0 := by
  apply smooth_tests_separate
  intro v
  obtain ⟨g,hg,h0,h1,d0,d1,ha⟩ := v.property
  have eqn : cellRestrict ⟨g,hg.continuous⟩=v.val := Lp.ext ((cell_restrict_ae _).trans ha)
  have he := green_on_clamped_test g hg h0 h1 d0 d1 x
  rw [h,inner_zero_left,eqn] at he
  rw [inner_zero_left]; exact he.symm

end KS.Stability