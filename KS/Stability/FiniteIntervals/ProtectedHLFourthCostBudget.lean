import KS.Stability.FiniteIntervals.ProtectedHLRemainderCosts

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

noncomputable def finiteProtectedHLFourthCostCoefficient (B C eps : ℝ) : ℝ :=
  (4*C^2*B^2)/(4*eps)+(16*(B^2+4))/(4*eps)+
    (8*(1+B^2))/eps^3+(2/eps)*(15*B^2)

/-- All four remaining pointwise costs have the same second/fourth-moment
budget. The constant depends only on the fixed cap and Young parameters. -/
theorem finiteProtectedHL_fourth_cost_budget {phi v V D B C temp psixx eps : ℝ}
    (heps : 0<eps) (hv : |v|≤2) (hphi : |phi|≤D)
    (hDB : D≤B) (hB : 1≤B) (hcurv : |temp*psixx|≤C*D^2) :
    (temp^2*psixx^2*v^2)/(4*eps)+
      ((phi-v)*(phi*v-(v^2+V)/2))^2/(4*eps)+
      (v^3/3+D^2*v)^2/eps^3+
      (2/eps)*|(phi-v)*(phi*(v^4/12+D^2*v^2/2)-v^5/15-D^2*v^3/3)|≤
      finiteProtectedHLFourthCostCoefficient B C eps*(D^2+v^4+V^2) := by
  let E := D^2+v^4+V^2
  have hD : 0≤D := (abs_nonneg phi).trans hphi
  have hDE : D^2≤E := by dsimp [E]; nlinarith only [sq_nonneg (v^2),sq_nonneg V]
  have hGE : v^4+D^2≤E := by dsimp [E]; nlinarith only [sq_nonneg V]
  have h₁ := div_le_div_of_nonneg_right
    ((finiteProtectedHL_curvature_cost hv hD hDB hcurv).trans
      (mul_le_mul_of_nonneg_left hDE (by positivity : 0≤4*C^2*B^2)))
    (by positivity : 0≤4*eps)
  have h₂ := div_le_div_of_nonneg_right
    (finiteProtectedHL_P0_cost (V := V) hv hphi hDB) (by positivity : 0≤4*eps)
  have h₃ := div_le_div_of_nonneg_right
    ((finiteProtectedHL_G_cost hv hD hDB).trans
      (mul_le_mul_of_nonneg_left hGE (by positivity : 0≤8*(1+B^2))))
    (by positivity : 0≤eps^3)
  have h₄ := mul_le_mul_of_nonneg_left
    ((finiteProtectedHL_H_cost hv hphi hDB hB).trans
      (mul_le_mul_of_nonneg_left hGE (by positivity : 0≤15*B^2)))
    (by positivity : 0≤2/eps)
  have hsum := add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄
  convert hsum using 1
  dsimp only [finiteProtectedHLFourthCostCoefficient,E]
  ring


end KS.Stability
