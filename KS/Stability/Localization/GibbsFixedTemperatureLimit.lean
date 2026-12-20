import KS.Stability.Localization.GibbsApproximationIntegrable
open Set MeasureTheory Filter
open scoped Topology
namespace KS.Stability
/-- Fixed temperature passage for either weak current with no assumption
of integrability of the approximate Gibbs expressions. -/
theorem local_gibbs_fixed_temperature_limit {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (v B χ α β : Z→ℝ) (W : ℕ→Z→ℝ) (E : Z→ℝ)
    (t x : ℕ→Z→ℝ) (M : ℝ) (mp : 0≤M)
    (me : ∀ n,AEStronglyMeasurable (W n) μ) (cap : ∀ n,∀ᵐ z ∂μ,|W n z|≤M)
    (el : ∀ᵐ z ∂μ,Tendsto (fun n => W n z) atTop (𝓝 (E z)))
    (bi : Integrable B μ) (vi : Integrable (fun z => (v z)^4) μ)
    (sm : AEStronglyMeasurable χ μ ∧ AEStronglyMeasurable α μ ∧ AEStronglyMeasurable β μ)
    (em : ∀ n,AEStronglyMeasurable (t n) μ ∧ AEStronglyMeasurable (x n) μ)
    (ti : ∀ n,Integrable (fun z => (t n z)^2) μ) (xi : ∀ n,Integrable (fun z => (x n z)^4) μ)
    (tc : Tendsto (fun n => ∫ z,(t n z)^2 ∂μ) atTop (𝓝 0)) (xc : Tendsto (fun n => ∫ z,(x n z)^4 ∂μ) atTop (𝓝 0))
    (bounds : ∀ᵐ z ∂μ,|χ z*α z|≤M*(1+(v z)^2) ∧ |χ z*β z|≤M*(1+|v z|^3)) :
    let G := fun n z => W n z*(B z-χ z*(α z*t n z+β z*x n z))
    Tendsto (fun n => ∫ z,G n z ∂μ) atTop (𝓝 (∫ z,E z*B z ∂μ)) := by
  intro G
  have gi (n : ℕ) : Integrable (G n) μ := by
    have mg : AEStronglyMeasurable (G n) μ := (me n).mul (bi.aestronglyMeasurable.sub
      (sm.1.mul ((sm.2.1.mul (em n).1).add (sm.2.2.mul (em n).2))))
    apply local_gibbs_approximation_integrable μ v (t n) (x n) B (G n) (M*(1+M)) (by positivity) mg vi (ti n) (xi n) bi
    filter_upwards [cap n,bounds] with z hW h
    let A := (1+(v z)^2)*|t n z|
    let C := (1+|v z|^3)*|x n z|
    have ap : 0≤A := by dsimp [A]; positivity
    have cp : 0≤C := by dsimp [C]; positivity
    have H := abs_add_le ((χ z*α z)*t n z) ((χ z*β z)*x n z)
    have h1 := mul_le_mul_of_nonneg_right h.1 (abs_nonneg (t n z))
    have h2 := mul_le_mul_of_nonneg_right h.2 (abs_nonneg (x n z))
    simp only [abs_mul] at H h1 h2
    have J : |χ z*(α z*t n z+β z*x n z)|≤M*(A+C) := by
      rw [show χ z*(α z*t n z+β z*x n z)=(χ z*α z)*t n z+(χ z*β z)*x n z by ring]
      dsimp only [A,C]; nlinarith only [H,h1,h2]
    have K : |B z-χ z*(α z*t n z+β z*x n z)|≤|B z|+M*(A+C) := by
      have Bnd := abs_sub (B z) (χ z*(α z*t n z+β z*x n z))
      linarith only [Bnd,J]
    change |W n z*_|≤_
    rw [abs_mul]
    apply (mul_le_mul hW K (abs_nonneg _) mp).trans
    change M*(|B z|+M*(A+C))≤M*(1+M)*(|B z|+A+C)
    nlinarith only [mul_nonneg (sq_nonneg M) (abs_nonneg (B z)),mul_nonneg mp (add_nonneg ap cp)]
  have H := local_gibbs_test_passage μ v B χ (fun _ => 1) α β W E t x M mp me cap el bi vi ti xi tc xc
    (by simpa only [mul_one] using bounds) (by simpa only [mul_one] using gi)
  simpa only [mul_one,G] using H

end KS.Stability