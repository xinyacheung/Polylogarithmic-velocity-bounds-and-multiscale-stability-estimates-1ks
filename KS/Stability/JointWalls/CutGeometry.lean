import KS.Stability.PhysicalSpace.TubeTestFamily
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- Derivatives of a flat unit-core cutoff identify precisely where a
physical shell can contribute, and bound both spatial derivatives there. -/
theorem joint_wall_cut_geometry (ψ : Fin 4 → C(ℝ,ℝ)) (l d v e o u w t z B₁ B₂ : ℝ)
    (hw : 0<w) (hd : 0<d+e*t)
    (h1 : ∀ x,|ψ 1 x|≤B₁) (h2 : ∀ x,|ψ 2 x|≤B₂)
    (flat : ∀ x, |x|<1 → ψ 1 x=0 ∧ ψ 2 x=0) :
    let j := tubeCutJetFamily ψ l d v e o u w t
    let x := l+v*t+(d+e*t)*z
    |j 1 z|≤(d+e*t)*(B₁/w) ∧ |j 2 z|≤(d+e*t)^2*(B₂/w^2) ∧
    (j 1 z≠0 ∨ j 2 z≠0 → w≤|x-(o+u*t)|) := by
  intro j x
  let ξ := (x-(o+u*t))/w
  have j1 : j 1 z=((d+e*t)/w)*ψ 1 ξ := rfl
  have j2 : j 2 z=((d+e*t)/w)^2*ψ 2 ξ := rfl
  simp only [j1,j2,abs_mul,abs_of_nonneg (div_nonneg hd.le hw.le),abs_of_nonneg (sq_nonneg ((d+e*t)/w))]
  refine ⟨?_,?_,?_⟩
  · have H := mul_le_mul_of_nonneg_left (h1 ξ) (div_nonneg hd.le hw.le)
    exact H.trans_eq (by ring)
  · have H := mul_le_mul_of_nonneg_left (h2 ξ) (sq_nonneg ((d+e*t)/w))
    exact H.trans_eq (by ring)
  · intro active
    by_contra! h
    have hh : |ξ|<1 := by
      rw [show |ξ|=|x-(o+u*t)|/w by simp [ξ,abs_div,abs_of_pos hw]]
      exact (div_lt_one hw).mpr h
    obtain ⟨a,b⟩ := flat _ hh
    rcases active with act|act
    · exact act (by rw [a,mul_zero])
    · exact act (by rw [b,mul_zero])
end KS.Stability