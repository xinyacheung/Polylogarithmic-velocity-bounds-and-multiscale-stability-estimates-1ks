import KS.Stability.Reverse.JointShapeInteriorJets
open Set MeasureTheory
namespace KS.Stability

/-- The good-time curvature gate on the genuine normalized discrepancy gives
the 2nd, 3rd and 4th jets with exponents 13, 9 and 5, respectively. Here
θ=M^{-κ}; no interpolation conclusion is assumed. -/
theorem reverse_joint_shape_curvature_powers (f : ℝ → ℝ) (cf : ContDiff ℝ 6 f)
    {l θ C : ℝ} (tp : 0<θ) (cp : 0≤C) :
    let I := Icc l (l+16*θ^4)
    (∫ x in l..(l+16*θ^4),(iteratedDeriv 2 f x)^2)≤C^2*θ^30 →
    (∀ x∈I,|iteratedDeriv 6 f x|≤C/θ^3) →
    ∀ x∈I, |iteratedDeriv 2 f x|≤99361*C*θ^13 ∧
      |iteratedDeriv 3 f x|≤6210*C*θ^9 ∧ |iteratedDeriv 4 f x|≤388*C*θ^5 := by
  intro I en hi
  let g := iteratedDeriv 2 f
  have cg : ContDiff ℝ 4 g := by
    change ContDiff ℝ 4 (iteratedDeriv 2 f)
    simpa [iteratedDeriv_succ,iteratedDeriv_zero] using
      (show ContDiff ℝ 4 (deriv (deriv f)) from cf.deriv'.deriv')
  have e : (∫ x in l..(l+16*θ^4),g x^2)≤θ^4*(C*θ^13)^2 := by
    dsimp only [g]; convert en using 1; ring
  have high : ∀ x∈I,|iteratedDeriv 4 g x|≤C/θ^3 := by
    intro x hx
    simpa only [g,iteratedDeriv_succ,iteratedDeriv_zero] using hi x hx
  have j := reverse_joint_shape_interior_jets g cg (s:=θ^4) (l:=l) (by positivity)
    (show 0≤C*θ^13 by positivity) (show 0≤C/θ^3 by positivity) e high
  intro x hx
  rcases j x hx with ⟨a,b,c⟩
  have A : |g x|≤99361*C*θ^13 := a.trans_eq (by field_simp; ring)
  have B : |deriv g x|≤6210*C*θ^9 := b.trans_eq (by field_simp; ring)
  have K : |iteratedDeriv 2 g x|≤388*C*θ^5 := c.trans_eq (by field_simp; ring)
  exact ⟨A,by simpa only [g,iteratedDeriv_succ] using B,by simpa only [g,iteratedDeriv_succ,iteratedDeriv_zero] using K⟩
end KS.Stability
