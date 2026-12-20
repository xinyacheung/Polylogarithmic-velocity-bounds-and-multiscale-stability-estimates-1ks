import KS.Stability.Reverse.PrincipalConjugation
import KS.Stability.Estimates.SameWindowPhysicalCancellation
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

theorem reverse_second_conjugation {p dp z : CellL2} (H : CellZeroTraceJet p dp z) (B A : C(ℝ,ℝ))
    (hB : ∀ x,HasDerivAt B (A x) x) {K : ℝ≥0} (hA : LipschitzWith K A)
    (B₂ A₂ : C(ℝ,ℝ)) (hB₂ : ∀ x,HasDerivAt B₂ (A₂ x) x) {K₂ : ℝ≥0} (hA₂ : LipschitzWith K₂ A₂)
    (bv : ∀ x,B₂ x=2*B x) (av : ∀ x,A₂ x=2*A x) :
    let E := ancestorExpC B
    let hD := (ancestor_exp_rough_qualification B A hB hA).2.2
    let P := ancestorExp B p
    let D := cellMulC E dp+cellMulC (E*A) p
    let _Z := cellMulC E z+(2:ℝ) • cellMulC (E*A) dp+weakDerivProduct (E*A) hD p
    let E₂ := ancestorExpC B₂
    let h₂ := (ancestor_exp_rough_qualification B₂ A₂ hB₂ hA₂).2.2
    let Z₂ := cellMulC E₂ z+(2:ℝ) • cellMulC (E₂*A₂) dp+weakDerivProduct (E₂*A₂) h₂ p
    (-(inner ℝ p Z₂)) = ∫ x, ((D x)^2-(A x*P x)^2) ∂cellMeasure := by
  intro E hD P D Z E₂ h₂ Z₂
  let D₂ := cellMulC E₂ dp+cellMulC (E₂*A₂) p
  have H₂ := ancestor_exp_rough_jet H B₂ A₂ hB₂ hA₂
  have bean := zero_derivative_jet_pair H₂.2 H
  change inner ℝ D₂ dp= -inner ℝ Z₂ p at bean
  rw [real_inner_comm p Z₂] at bean
  rw [←bean,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [reverse_weighted_jet_reps p dp z B A hB hA,
    reverse_weighted_jet_reps p dp z B₂ A₂ hB₂ hA₂] with x H J
  obtain ⟨p₁,d,_⟩ := H
  have dd := J.2.1
  change P x=E x*p x at p₁
  change D x=E x*(dp x+A x*p x) at d
  change D₂ x=E₂ x*(dp x+A₂ x*p x) at dd
  have ex : E₂ x=E x*E x := by
    change Real.exp (B₂ x)=Real.exp (B x)*Real.exp (B x)
    rw [bv,two_mul,Real.exp_add]
  simp only [Real.inner_apply,dd,p₁,d,ex,av]
  ring

end KS.Stability
