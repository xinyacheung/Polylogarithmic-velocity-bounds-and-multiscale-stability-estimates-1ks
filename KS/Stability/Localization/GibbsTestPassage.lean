import KS.Stability.Localization.ContactJetErrorLimit
open Set MeasureTheory Filter
open scoped Topology
namespace KS.Stability
/-- Fixed temperature passage for a Gibbs test. Uniformly bounded
weights converge pointwise, while the two jet errors use only their
natural spacetime moments. -/
theorem local_gibbs_test_passage {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (w B χ τ0 α β : Z→ℝ) (W : ℕ→Z→ℝ) (E : Z→ℝ)
    (t x : ℕ→Z→ℝ) (M : ℝ) (mp : 0≤M)
    (me : ∀ n,AEStronglyMeasurable (W n) μ) (cap : ∀ n,∀ᵐ z ∂μ,|W n z|≤M)
    (Wlim : ∀ᵐ z ∂μ,Tendsto (fun n => W n z) atTop (𝓝 (E z)))
    (bi : Integrable B μ) (wi : Integrable (fun z => (w z)^4) μ)
    (ti : ∀ n,Integrable (fun z => (t n z)^2) μ) (xi : ∀ n,Integrable (fun z => (x n z)^4) μ)
    (tc : Tendsto (fun n => ∫ z,(t n z)^2 ∂μ) atTop (𝓝 0)) (xc : Tendsto (fun n => ∫ z,(x n z)^4 ∂μ) atTop (𝓝 0))
    (bounds : ∀ᵐ z ∂μ,|χ z*τ0 z*α z|≤M*(1+(w z)^2) ∧ |χ z*τ0 z*β z|≤M*(1+|w z|^3)) :
    let G := fun n z => W n z*(B z-χ z*τ0 z*(α z*t n z+β z*x n z))
    (∀ n,Integrable (G n) μ) →
    Tendsto (fun n => ∫ z,G n z ∂μ) atTop (𝓝 (∫ z,E z*B z ∂μ)) := by
  intro G gi
  let base := fun n z => W n z*B z
  have sm (n : ℕ) : AEStronglyMeasurable (base n) μ := (me n).mul bi.aestronglyMeasurable
  have bd (n : ℕ) : ∀ᵐ z ∂μ,‖base n z‖≤M*|B z| := (cap n).mono fun z hz => by
    change |W n z*B z|≤_; rw [abs_mul]; exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)
  have I : Integrable (fun z => M*|B z|) μ := bi.abs.const_mul _
  have baseI (n : ℕ) : Integrable (base n) μ := I.mono' (sm n) (bd n)
  have con := tendsto_integral_of_dominated_convergence (fun z => M*|B z|) sm I bd
    (Wlim.mono fun z hz => hz.mul_const (B z))
  let dif := fun n z => G n z-base n z
  have fee (n : ℕ) : ∀ᵐ z ∂μ,|dif n z|≤(M*M)*((1+(w z)^2)*|t n z|+(1+|w z|^3)*|x n z|) := by
    filter_upwards [cap n,bounds] with z hW h
    have eq : dif n z= -(W n z)*((χ z*τ0 z*α z)*t n z+(χ z*τ0 z*β z)*x n z) := by dsimp [dif,G,base]; ring
    rw [eq,abs_mul,abs_neg]
    apply (mul_le_mul hW (abs_add_le ..) (abs_nonneg _) mp).trans
    simp only [abs_mul]
    have A := mul_le_mul_of_nonneg_right h.1 (abs_nonneg (t n z))
    have D := mul_le_mul_of_nonneg_right h.2 (abs_nonneg (x n z))
    simp only [abs_mul] at A D
    exact (mul_le_mul_of_nonneg_left (add_le_add A D) mp).trans_eq (by ring)
  have D := local_contact_jet_error_limit μ w t x dif (M*M) (mul_nonneg mp mp) wi
    (fun n => (gi n).sub (baseI n)) ti xi tc xc fee
  have S := D.add con
  simp only [zero_add] at S
  apply S.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [dif]
  rw [integral_sub (gi n) (baseI n),sub_add_cancel]
end KS.Stability