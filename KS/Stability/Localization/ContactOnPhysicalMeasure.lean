import KS.Stability.Localization.BurgersContactRing
open Set MeasureTheory Filter
namespace KS.Stability
/-- The strict-contact contradiction directly on physical volume.
The cutoff may vanish, and all small errors use the same Gibbs mass. -/
theorem local_contact_on_physical_measure {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (W b q v : Z → ℝ) (δ : ℝ) (hd : 0<δ)
    (wi : Integrable W μ) (positive : 0<∫ z,W z ∂μ) (nn : ∀ᵐ z ∂μ,0≤W z)
    (localBounds : ∀ᵐ z ∂μ,W z≠0 → b z≤ -δ ∧ (q z)^2≤3*δ/4)
    (vi : Integrable (fun z => W z*(v z)^2) μ) :
    let B := fun z => W z*(b z+(v z)^2/2)
    let E := fun z => W z*(((v z)^2/2)*(b z+(v z)^2/2)+((v z)^3/3)*(q z-v z))
    Integrable B μ → Integrable E μ →
    -(δ/4)*(∫ z,W z ∂μ)≤∫ z,B z ∂μ →
    -(δ^2/16)*(∫ z,W z ∂μ)≤∫ z,E z ∂μ → False := by
  intro B E bi ei bmin emin
  let V := fun z => W z*(v z)^2
  have Bnd := integral_mono_ae bi ((wi.const_mul (-δ)).add (vi.div_const 2)) (by
    filter_upwards [nn,localBounds] with z h box
    change W z*(b z+(v z)^2/2)≤ -δ*W z+W z*(v z)^2/2
    by_cases zero : W z=0
    · simp [zero]
    · nlinarith only [mul_le_mul_of_nonneg_left (box zero).1 h])
  have End := integral_mono_ae ei (vi.const_mul (-(δ/4))) (by
    filter_upwards [nn,localBounds] with z h box
    change W z*_≤ -(δ/4)*(W z*(v z)^2)
    by_cases zero : W z=0
    · simp [zero]
    · have signed := local_contact_signed_quartic (b z) (q z) (v z) δ (box zero).1 (box zero).2
      exact (mul_le_mul_of_nonneg_left signed h).trans_eq (by ring))
  change (∫ z,B z ∂μ)≤∫ z,-δ*W z+V z/2 ∂μ at Bnd
  change (∫ z,E z ∂μ)≤∫ z,-(δ/4)*V z ∂μ at End
  rw [integral_add (wi.const_mul _) (vi.div_const _),integral_const_mul,integral_div] at Bnd
  rw [integral_const_mul] at End
  have vlow : (3*δ/2)*(∫ z,W z ∂μ)≤∫ z,V z ∂μ := by linarith only [Bnd,bmin]
  nlinarith only [mul_le_mul_of_nonneg_left vlow hd.le,End,emin,mul_pos (sq_pos_of_pos hd) positive]
end KS.Stability