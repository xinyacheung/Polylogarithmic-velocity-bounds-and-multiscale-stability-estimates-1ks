import KS.Stability.Localization.GibbsFixedTemperatureLimit
import KS.Stability.Localization.CenteredGibbsCoefficientPrice
open Set MeasureTheory Filter
open scoped Topology
namespace KS.Stability
/-- Both centered weak forms survive the one true smoothing limit at
fixed temperature. Bulk and ring terms keep the identical weight. -/
theorem local_gibbs_pair_limit {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsFiniteMeasure μ]
    (v χ H Q D J E : Z→ℝ) (W t x : ℕ→Z→ℝ) (p τ K : ℝ) (kp : 0≤K)
    (sm : AEStronglyMeasurable v μ ∧ AEStronglyMeasurable χ μ)
    (vi : Integrable (fun z => (v z)^4) μ)
    (ih : Integrable H μ) (iq : Integrable Q μ) (id : Integrable D μ) (ij : Integrable J μ)
    (ch : ∀ᵐ z ∂μ,|χ z|≤K) (mw : ∀ n,AEStronglyMeasurable (W n) μ)
    (cw : ∀ n,∀ᵐ z ∂μ,|W n z|≤K) (me : AEStronglyMeasurable E μ) (ce : ∀ᵐ z ∂μ,|E z|≤K)
    (el : ∀ᵐ z ∂μ,Tendsto (fun n => W n z) atTop (𝓝 (E z)))
    (em : ∀ n,AEStronglyMeasurable (t n) μ ∧ AEStronglyMeasurable (x n) μ)
    (ti : ∀ n,Integrable (fun z => (t n z)^2) μ) (xi : ∀ n,Integrable (fun z => (x n z)^4) μ)
    (tc : Tendsto (fun n => ∫ z,(t n z)^2 ∂μ) atTop (𝓝 0)) (xc : Tendsto (fun n => ∫ z,(x n z)^4 ∂μ) atTop (𝓝 0)) :
    let η := fun z => (v z)^2/2
    let f := fun z => (v z)^3/3
    (∀ n,(∫ z,W n z*(H z+τ*D z-χ z*(t n z+p*x n z)) ∂μ)=0 ∧
      0≤∫ z,W n z*(Q z+τ*J z-χ z*(η z*t n z+(p*η z+f z)*x n z)) ∂μ) →
    (∫ z,E z*H z ∂μ)+τ*(∫ z,E z*D z ∂μ)=0 ∧ 0≤(∫ z,E z*Q z ∂μ)+τ*(∫ z,E z*J z ∂μ) := by
  intro η f bal
  obtain ⟨M,mp,km,C⟩ := local_centered_gibbs_coefficient_price p K kp
  have cap (n : ℕ) := (cw n).mono fun z hz => hz.trans km
  have b1 := local_gibbs_fixed_temperature_limit μ v (fun z => H z+τ*D z) χ (fun _ => 1) (fun _ => p)
    W E t x M mp mw cap el (ih.add (id.const_mul τ)) vi ⟨sm.2,aestronglyMeasurable_const,aestronglyMeasurable_const⟩
    em ti xi tc xc (ch.mono fun z hz => (C (v z) _ hz).1)
  have emη : AEStronglyMeasurable η μ := by
    simpa only [η,div_eq_mul_inv,Pi.pow_apply] using (sm.1.pow 2).mul_const (2:ℝ)⁻¹
  have emf : AEStronglyMeasurable f μ := by
    simpa only [f,div_eq_mul_inv,Pi.pow_apply] using (sm.1.pow 3).mul_const (3:ℝ)⁻¹
  have b2 := local_gibbs_fixed_temperature_limit μ v (fun z => Q z+τ*J z) χ η (fun z => p*η z+f z)
    W E t x M mp mw cap el (iq.add (ij.const_mul τ)) vi
    ⟨sm.2,emη,(emη.const_mul p).add emf⟩
    em ti xi tc xc (ch.mono fun z hz => (C (v z) _ hz).2)
  have bulk : (∫ z,E z*(H z+τ*D z) ∂μ)=0 := by
    apply tendsto_nhds_unique b1
    have eq (n : ℕ) := (bal n).1
    simpa only [one_mul,eq] using (tendsto_const_nhds (x:=(0:ℝ)) (f:=atTop (α:=ℕ)))
  have sign := ge_of_tendsto' b2 (fun n => (bal n).2)
  have split (B R : Z→ℝ) (ib : Integrable B μ) (ir : Integrable R μ) :
      (∫ z,E z*(B z+τ*R z) ∂μ)=(∫ z,E z*B z ∂μ)+τ*(∫ z,E z*R z ∂μ) := by
    have h := integral_add (ib.bdd_mul me ce) ((ir.bdd_mul me ce).const_mul τ)
    rw [←integral_const_mul,←h]
    apply integral_congr_ae; exact Eventually.of_forall fun z => by ring
  exact ⟨(split H D ih id).symm.trans bulk,sign.trans_eq (split Q J iq ij)⟩

end KS.Stability