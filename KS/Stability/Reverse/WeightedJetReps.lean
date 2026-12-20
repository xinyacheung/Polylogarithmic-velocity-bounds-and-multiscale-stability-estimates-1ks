import KS.Stability.Clamped.ReverseLocalRoughMultiplier
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

/-- Curvature and slope representatives of the once-conjugated clamped
test. The derivative of the Lipschitz slope is retained a.e. -/
theorem reverse_weighted_jet_reps (p dp z : CellL2) (B A : C(ℝ,ℝ))
    (hB : ∀ x,HasDerivAt B (A x) x) {K : ℝ≥0} (hA : LipschitzWith K A) :
    let E := ancestorExpC B
    let hD := (ancestor_exp_rough_qualification B A hB hA).2.2
    let P := ancestorExp B p
    let D := cellMulC E dp+cellMulC (E*A) p
    let Z := cellMulC E z+(2:ℝ) • cellMulC (E*A) dp+weakDerivProduct (E*A) hD p
    ∀ᵐ x ∂cellMeasure,P x=E x*p x ∧ D x=E x*(dp x+A x*p x) ∧
      Z x=E x*(z x+2*A x*dp x+((A x)^2+deriv (A:ℝ → ℝ) x)*p x) := by
  intro E hD P D Z
  let Z₁ := cellMulC E z
  let Z₂ := cellMulC (E*A) dp
  let Z₃ := weakDerivProduct (E*A) hD p
  have B' (x : ℝ) : HasDerivAt E (E x*A x) x := by
    simpa only [E,ancestorExpC,ContinuousMap.coe_mk,mul_comm] using (hB x).exp
  have H := ae_restrict_of_ae (s := Ioc (0:ℝ) 1) hA.ae_differentiableAt_real
  filter_upwards [H,cell_mulC_ae E p,Lp.coeFn_add (cellMulC E dp) (cellMulC (E*A) p),
    cell_mulC_ae E dp,cell_mulC_ae (E*A) p,Lp.coeFn_add (Z₁+(2:ℝ) • Z₂) Z₃,
    Lp.coeFn_add Z₁ ((2:ℝ) • Z₂),Lp.coeFn_smul (2:ℝ) Z₂,
    cell_mulC_ae E z,cell_mulC_ae (E*A) dp,weak_deriv_product_ae (E*A) hD p] with x hx hP d₀ d₁ d₂ z₀ z₁ z₂ z₃ z₄ z₅
  have prod : deriv ((E*A):ℝ → ℝ) x=(E x*A x)*A x+E x*deriv (A:ℝ → ℝ) x :=
    ((B' x).mul hx.hasDerivAt).deriv
  refine ⟨hP,?_,?_⟩
  · dsimp only [D]
    rw [d₀]
    simp only [Pi.add_apply,d₁,d₂,ContinuousMap.mul_apply]
    ring
  · change (Z₁+(2:ℝ) • Z₂+Z₃) x=_
    rw [z₀]
    simp only [Pi.add_apply,z₁,z₂,Pi.smul_apply,smul_eq_mul,Z₁,Z₂,Z₃,z₃,z₄,z₅,ContinuousMap.coe_mul,prod,ContinuousMap.mul_apply]
    ring
end KS.Stability
