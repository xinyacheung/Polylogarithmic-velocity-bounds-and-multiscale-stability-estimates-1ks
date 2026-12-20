import KS.Stability.Localization.ContactOnPhysicalMeasure
open Set MeasureTheory Filter
namespace KS.Stability
/-- Both cutoff errors are priced against the same physical Gibbs mass.
The temperature is chosen using only ring integrability and inner volume. -/
theorem local_contact_from_gibbs_balances {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (inner : Set Z) (mi : MeasurableSet inner)
    (χ F b q v d e cap : Z→ℝ) (a δ : ℝ) (hd : 0<δ) (hi : 0<μ.real inner)
    (nn : ∀ᵐ z ∂μ,0≤χ z) (core : ∀ z∈inner,1≤χ z ∧ a≤F z)
    (loc : ∀ᵐ z ∂μ,χ z≠0 → b z≤ -δ ∧ (q z)^2≤3*δ/4)
    (ring : ∀ᵐ z ∂μ,(d z≠0 ∨ e z≠0) → F z≤a)
    (cd : ∀ᵐ z ∂μ,|d z|≤cap z) (ce : ∀ᵐ z ∂μ,|e z|≤cap z) (ci : Integrable cap μ) :
    ¬ (∀ τ>0,
      let W := fun z => χ z*Real.exp (F z/τ)
      let B := fun z => W z*(b z+(v z)^2/2)
      let E := fun z => W z*(((v z)^2/2)*(b z+(v z)^2/2)+((v z)^3/3)*(q z-v z))
      let D := fun z => Real.exp (F z/τ)*d z
      let J := fun z => Real.exp (F z/τ)*e z
      Integrable W μ ∧ Integrable (fun z => W z*(v z)^2) μ ∧ Integrable B μ ∧ Integrable E μ ∧
      Integrable D μ ∧ Integrable J μ ∧
      (∫ z,B z ∂μ)+τ*(∫ z,D z ∂μ)=0 ∧ 0≤(∫ z,E z ∂μ)+τ*(∫ z,J z ∂μ)) := by
  intro balances
  let L := (∫ z,cap z ∂μ)/μ.real inner
  have lp : 0≤L := div_nonneg (integral_nonneg_of_ae (cd.mono fun z h => (abs_nonneg _).trans h)) hi.le
  let m := min (δ/4) (δ^2/16)
  have mp : 0<m := lt_min (by positivity) (by positivity)
  let τ := m/(1+L)
  have den : 0<1+L := by linarith
  have tp : 0<τ := div_pos mp den
  have fee : τ*L≤m := by
    have H := (div_mul_cancel₀ m den.ne' : τ*(1+L)=m)
    linarith only [H,tp]
  obtain ⟨wi,vi,bi,ei,di,ji,bal,ent⟩ := balances τ tp
  have D := local_contact_ring_price μ inner mi cap χ F d a τ tp hi wi nn core
    (ring.mono fun z h ne => h (Or.inl ne)) cd ci di
  have J := local_contact_ring_price μ inner mi cap χ F e a τ tp hi wi nn core
    (ring.mono fun z h ne => h (Or.inr ne)) ce ci ji
  let mass := ∫ z,χ z*Real.exp (F z/τ) ∂μ
  have cost : τ*(∫ z,cap z ∂μ)/μ.real inner≤m := by simpa only [L,mul_div_assoc] using fee
  have smallD := (div_le_iff₀ D.1).mp ((D.2.trans cost).trans (min_le_left ..))
  have smallJ := (div_le_iff₀ J.1).mp ((J.2.trans cost).trans (min_le_right ..))
  apply local_contact_on_physical_measure μ _ b q v δ hd wi D.1
    (nn.mono fun z h => mul_nonneg h (Real.exp_pos _).le)
    (loc.mono fun z h hz => h (fun zero => hz (by simp [zero]))) vi bi ei
  · have H := mul_le_mul_of_nonneg_left (le_abs_self (∫ z,Real.exp (F z/τ)*d z ∂μ)) tp.le
    linarith only [H,bal,smallD]
  · have H := mul_le_mul_of_nonneg_left (le_abs_self (∫ z,Real.exp (F z/τ)*e z ∂μ)) tp.le
    linarith only [H,ent,smallJ]
end KS.Stability