import KS.Stability.Reverse.WeightedJetReps
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

/-- The two-sided fourth-order product of the raw jet and the doubled
weight is exactly a difference of squares of the once-conjugated jet. -/
theorem reverse_principal_conjugation (p dp z : CellL2) (B A : C(ℝ,ℝ))
    (hB : ∀ x,HasDerivAt B (A x) x) {K : ℝ≥0} (hA : LipschitzWith K A)
    (B₂ A₂ : C(ℝ,ℝ)) (hB₂ : ∀ x,HasDerivAt B₂ (A₂ x) x) {K₂ : ℝ≥0} (hA₂ : LipschitzWith K₂ A₂)
    (bv : ∀ x,B₂ x=2*B x) (av : ∀ x,A₂ x=2*A x) :
    let E := ancestorExpC B
    let hD := (ancestor_exp_rough_qualification B A hB hA).2.2
    let P := ancestorExp B p
    let D := cellMulC E dp+cellMulC (E*A) p
    let Z := cellMulC E z+(2:ℝ) • cellMulC (E*A) dp+weakDerivProduct (E*A) hD p
    let E₂ := ancestorExpC B₂
    let h₂ := (ancestor_exp_rough_qualification B₂ A₂ hB₂ hA₂).2.2
    let Z₂ := cellMulC E₂ z+(2:ℝ) • cellMulC (E₂*A₂) dp+weakDerivProduct (E₂*A₂) h₂ p
    inner ℝ z Z₂= ∫ x, ((Z x+(A x)^2*P x)^2-
      (2*A x*D x+deriv (A:ℝ → ℝ) x*P x)^2) ∂cellMeasure := by
  intro E hD P D Z E₂ h₂ Z₂
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [reverse_weighted_jet_reps p dp z B A hB hA,
    reverse_weighted_jet_reps p dp z B₂ A₂ hB₂ hA₂] with x H J
  obtain ⟨p₁,d,z₁⟩ := H
  have zz := J.2.2
  change P x=E x*p x at p₁
  change D x=E x*(dp x+A x*p x) at d
  change Z x=E x*(z x+2*A x*dp x+((A x)^2+deriv (A : ℝ → ℝ) x)*p x) at z₁
  change Z₂ x=E₂ x*(z x+2*A₂ x*dp x+((A₂ x)^2+deriv (A₂ : ℝ → ℝ) x)*p x) at zz
  have db : deriv (A₂ : ℝ → ℝ) x=2*deriv (A : ℝ → ℝ) x := by
    rw [show (A₂:ℝ → ℝ)=fun x => 2*A x from funext av]
    exact deriv_const_mul_field 2
  have ex : E₂ x=E x*E x := by
    change Real.exp (B₂ x)=Real.exp (B x)*Real.exp (B x)
    rw [bv,two_mul,Real.exp_add]
  simp only [Real.inner_apply,zz,p₁,d,z₁,db,ex,av]
  ring
end KS.Stability
