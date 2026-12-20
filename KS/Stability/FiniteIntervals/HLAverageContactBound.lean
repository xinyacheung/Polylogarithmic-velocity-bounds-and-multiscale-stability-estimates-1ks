import KS.Stability.FiniteIntervals.HLAverageSlope
open MeasureTheory
namespace KS.Stability
/-- First contact inequality with the actual variance, averaged pressure,
and both signed boundary residuals still separated. -/
theorem finite_HL_average_contact_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (w u e dt dx Et Ex : Ω → ℝ) (temp m₀ D α : ℝ)
    (hw : Integrable w μ) (hu : Integrable (fun x => w x*u x) μ)
    (hu₂ : Integrable (fun x => w x*(u x)^2) μ) (he : Integrable (fun x => w x*e x) μ)
    (hd : Integrable (fun x => w x*dt x) μ) (hx : Integrable (fun x => w x*dx x) μ)
    (hT : Integrable Et μ) (hX : Integrable Ex μ)
    (wp : ∀ᵐ x ∂μ,0≤w x) (Apos : 0<∫ x,w x ∂μ) (hp : 0<temp)
    (ub : ∀ᵐ x ∂μ,w x≠0 → |u x|≤1) (mb : |m₀|≤1)
    (bt : ∀ᵐ x ∂μ,w x≠0 → |dt x|≤α) (bx : ∀ᵐ x ∂μ,w x≠0 → |dx x|≤α)
    (time : (∫ x, w x*(-(m₀^2/2)-D+dt x+(u x)^2/2-e x)/temp + Et x ∂μ)=0)
    (space : (∫ x, w x*(m₀+dx x-u x)/temp + Ex x ∂μ)=0) :
    let A := ∫ x,w x ∂μ
    let m := (∫ x,w x*u x ∂μ)/A
    let V := (∫ x,w x*(u x-m)^2 ∂μ)/A
    |m|≤1 ∧ |m-m₀|≤α+temp*|∫ x,Ex x ∂μ|/A ∧
    D≤V/2+2*α+|(∫ x,w x*e x ∂μ)/A|+
      temp*(|∫ x,Ex x ∂μ|+|∫ x,Et x ∂μ|)/A := by
  intro A m V
  have H := finite_HL_average_defect μ w u e dt Et temp m₀ D hw hu hu₂ he hd hT Apos hp time
  have S := finite_HL_average_slope μ w u dx Ex temp m₀ α hw hu hx hX wp bx Apos hp space
  have M : |m|≤1 := by
    dsimp only [m]; rw [abs_div,abs_of_pos Apos]
    exact (div_le_iff₀ Apos).mpr (finite_HL_weighted_abs μ w u hw 1 wp ub)
  have bd := (div_le_iff₀ Apos).mpr ((le_abs_self _).trans (finite_HL_weighted_abs μ w dt hw α wp bt))
  have squares : (m^2-m₀^2)/2≤|m-m₀| := by
    have B := (abs_add_le m m₀).trans (add_le_add M mb)
    have Q := mul_le_mul_of_nonneg_left B (abs_nonneg (m-m₀))
    rw [←abs_mul] at Q
    have sq := (le_abs_self _).trans Q
    linarith only [sq]
  have edge := mul_le_mul_of_nonneg_left (le_abs_self (∫ x,Et x ∂μ)) hp.le
  have edge' := div_le_div_of_nonneg_right edge Apos.le
  change D=V/2+(m^2-m₀^2)/2+_ -_ +_ at H
  change |m-m₀|≤α+_ at S
  refine ⟨M,S,?_⟩
  rw [mul_add,add_div]
  linarith only [H,S,squares,bd,edge',neg_le_abs ((∫ x,w x*e x ∂μ)/A)]
end KS.Stability
