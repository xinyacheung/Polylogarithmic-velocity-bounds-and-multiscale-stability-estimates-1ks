import KS.Stability.Localization.GibbsTestPassage
open Set MeasureTheory Filter
namespace KS.Stability
/-- Each approximate Gibbs integrand is integrable from the same
quadratic and fourth moments as the limit passage. -/
theorem local_gibbs_approximation_integrable {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (v t x B G : Z→ℝ) (M : ℝ) (mp : 0≤M)
    (sm : AEStronglyMeasurable G μ) (vi : Integrable (fun z => (v z)^4) μ)
    (ti : Integrable (fun z => (t z)^2) μ) (xi : Integrable (fun z => (x z)^4) μ)
    (bi : Integrable B μ)
    (cap : ∀ᵐ z ∂μ,|G z|≤M*(|B z|+(1+(v z)^2)*|t z|+(1+|v z|^3)*|x z|)) :
    Integrable G μ := by
  let V := fun z => 1+(v z)^4+(t z)^2+(x z)^4
  have iv : Integrable V μ := (((integrable_const 1).add vi).add ti).add xi
  apply ((bi.abs.add (iv.const_mul 4)).const_mul M).mono' sm
  filter_upwards [cap] with z h
  have E := local_contact_jet_error_price (v z) (t z) (x z) 1 zero_lt_one
  simp only [mul_one,div_one] at E
  apply h.trans
  change M*(_+_+_)≤M*(|B z|+4*V z)
  apply mul_le_mul_of_nonneg_left _ mp
  dsimp only [V]
  linarith only [E]
end KS.Stability