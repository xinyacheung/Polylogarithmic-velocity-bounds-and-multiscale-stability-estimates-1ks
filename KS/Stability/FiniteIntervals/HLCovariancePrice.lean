import KS.Stability.FiniteIntervals.HLCenteredMoments
open MeasureTheory
namespace KS.Stability
/-- Center the coefficient of v²−V before estimating it. The constant
time derivative of the contact tangent has zero cost in the true mass. -/
theorem finite_HL_covariance_price {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (w v k l : Ω → ℝ) (k₀ α β : ℝ) (hw : Integrable w μ)
    (h₂ : Integrable (fun x => w x*(v x)^2) μ) (pos : ∀ᵐ x ∂μ,0≤w x)
    (Ap : 0<∫ x,w x ∂μ) (hα : 0≤α) (hβ : 0≤β) :
    let A := ∫ x,w x ∂μ
    let V := (∫ x,w x*(v x)^2 ∂μ)/A
    let I := fun x => w x*(k x*((v x)^2-V)/2+l x*(v x)^3/3)
    Integrable I μ →
    (∀ᵐ x ∂μ,w x≠0 → |v x|≤2 ∧ |k x-k₀|≤α ∧ |l x|≤β) →
    (∫ x,I x ∂μ)/A≤(α+2*β/3)*V := by
  intro A V I int eff
  have vA : V*A=∫ x,w x*(v x)^2 ∂μ := div_mul_cancel₀ _ Ap.ne'
  have V₀ : 0≤V := div_nonneg (integral_nonneg_of_ae (pos.mono fun x hx => mul_nonneg hx (sq_nonneg _))) Ap.le
  let c := k₀/2+α/2+2*β/3
  let d := (α-k₀)*V/2
  have H := integral_mono_ae int ((h₂.const_mul c).add (hw.const_mul d)) (by
    filter_upwards [pos,eff] with x hx bound
    change I x≤c*(w x*(v x)^2)+d*w x
    by_cases zero : w x=0
    · simp [I,zero]
    obtain ⟨small,swing,side⟩ := bound zero
    have B : |(v x)^2-V|≤(v x)^2+V := by
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (sq_nonneg _),abs_of_nonneg V₀])
    have KB := mul_le_mul swing B (abs_nonneg _) hα
    rw [←abs_mul] at KB
    have KB' := (le_abs_self _).trans KB
    have LB := mul_le_mul side small (abs_nonneg _) hβ
    rw [←abs_mul] at LB
    have LP := mul_le_mul_of_nonneg_right ((le_abs_self _).trans LB) (sq_nonneg (v x))
    have each : k x*((v x)^2-V)/2+l x*(v x)^3/3 ≤ c*(v x)^2+d := by
      dsimp only [c,d]; linarith only [KB',LP]
    dsimp only [I]
    exact (mul_le_mul_of_nonneg_left each hx).trans_eq (by ring))
  change (∫ x,I x ∂μ)≤∫ x,c*(w x*(v x)^2)+d*w x ∂μ at H
  rw [integral_add (h₂.const_mul c) (hw.const_mul d),integral_const_mul,integral_const_mul] at H
  apply (div_le_iff₀ Ap).mpr
  change _≤c*(∫ x,w x*(v x)^2 ∂μ)+d*A at H
  rw [←vA] at H
  dsimp only [c,d] at H
  linarith only [H]
end KS.Stability

