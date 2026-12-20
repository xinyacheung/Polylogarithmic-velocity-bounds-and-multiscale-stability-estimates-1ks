import KS.Stability.Estimates.ShellCutoffGeometry
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- Uniform shell costs in a child reference chart. In physical coordinates
the shell width is w times childWidth, including each spatial derivative. -/
theorem shell_cutoff_in_cell : ∃ K : ℝ,0≤K ∧ ∀ o w : ℝ,0<w → 2*w<o → o+2*w<1 →
    ∃ q dq ddq : C(ℝ,ℝ), (∀ x,HasDerivAt q (dq x) x) ∧ (∀ x,HasDerivAt dq (ddq x) x) ∧
      (∀ x ∈ Ioo (o-w) (o+w),q x=1) ∧
      (∀ x,x ∉ Ioo (0:ℝ) 1 → q x=0 ∧ dq x=0 ∧ ddq x=0) ∧
      (∀ x,dq x≠0 ∨ ddq x≠0 → w≤ |x-o| ∧ |x-o| ≤ 2*w) ∧
      ∀ x, |dq x| ≤ w⁻¹*K ∧ |ddq x| ≤ w⁻¹^2*K := by
  obtain ⟨K,hK,H⟩ := shell_cutoff_geometry
  refine ⟨K,hK,?_⟩
  intro o w hw hl hr
  obtain ⟨q,dq,ddq,hq,hdq,_,hin,hout,cap⟩ := H o w hw
  refine ⟨q,dq,ddq,hq,hdq,?_,?_,?_,cap⟩
  · intro x hx
    exact (hin x (abs_lt.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩)).1
  · intro x hx
    apply hout x
    by_contra! h
    obtain ⟨h0,h1⟩ := abs_le.mp h
    exact hx ⟨by linarith only [hl,h0],by linarith only [hr,h1]⟩
  · intro x hx
    have H0 : ¬(dq x=0 ∧ ddq x=0) := fun h => hx.elim (fun h' => h' h.1) (fun h' => h' h.2)
    exact ⟨le_of_not_gt (fun h => H0 (hin x h).2),le_of_not_gt (fun h => H0 (hout x h).2)⟩
end KS.Stability