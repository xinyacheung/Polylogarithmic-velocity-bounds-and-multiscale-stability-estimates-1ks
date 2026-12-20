import KS.Stability.Localization.LateBoxMasses
open Set MeasureTheory Filter
namespace KS.Stability
/-- In a Galilean frame centered at the test gradient, the exact quartic
entropy flux has a strictly negative quadratic surplus at a failed
viscosity supersolution contact. -/
theorem local_contact_signed_quartic (b q v δ : ℝ) (hb : b≤ -δ) (hq : q^2≤3*δ/4) :
    (v^2/2)*(b+v^2/2)+(v^3/3)*(q-v)≤ -(δ/4)*v^2 := by
  nlinarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg v),mul_le_mul_of_nonneg_right hq (sq_nonneg v),
    mul_nonneg (sq_nonneg v) (sq_nonneg (v-2*q))]
/-- Two weak identities on a locked Gibbs test suffice, with the same
positive normalization. This permits small boundary-test remainders,
and requires no pointwise or essential bound on the solution. -/
theorem local_contact_two_errors {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] (b q v : Z → ℝ) (δ : ℝ) (hd : 0<δ)
    (bounds : ∀ᵐ z ∂μ,b z≤ -δ ∧ (q z)^2≤3*δ/4)
    (bi : Integrable b μ) (vi : Integrable (fun z => (v z)^2) μ)
    (ei : Integrable (fun z => ((v z)^2/2)*(b z+(v z)^2/2)+((v z)^3/3)*(q z-v z)) μ)
    (weakHeight : -(δ/4)≤∫ z,b z+(v z)^2/2 ∂μ)
    (weakEntropy : -(δ^2/16)≤∫ z,((v z)^2/2)*(b z+(v z)^2/2)+((v z)^3/3)*(q z-v z) ∂μ) : False := by
  have B := integral_mono_ae bi (integrable_const (-δ)) (bounds.mono fun _ h => h.1)
  have E := integral_mono_ae ei (vi.const_mul (-(δ/4))) (bounds.mono fun z h => local_contact_signed_quartic _ _ _ _ h.1 h.2)
  change (∫ z,((v z)^2/2)*(b z+(v z)^2/2)+((v z)^3/3)*(q z-v z) ∂μ)≤∫ z,-(δ/4)*(v z)^2 ∂μ at E
  rw [integral_const_mul] at E
  rw [integral_add bi (vi.div_const 2),integral_div] at weakHeight
  simp only [integral_const,probReal_univ,one_smul] at B
  have core : 3*δ/2≤∫ z,(v z)^2 ∂μ := by linarith only [B,weakHeight]
  nlinarith only [mul_le_mul_of_nonneg_left core hd.le,E,weakEntropy,sq_pos_of_pos hd]
end KS.Stability
