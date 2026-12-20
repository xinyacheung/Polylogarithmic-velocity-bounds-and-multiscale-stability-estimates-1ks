import KS.Stability.Localization.BurgersObservables
open Set MeasureTheory Filter
open scoped Topology
namespace KS.Stability
/-- The two Burgers tested expressions (mass and quadratic entropy) have
common bounded coefficients on a fixed compact test box. -/
theorem local_burgers_tested_fluxes {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (u : ℕ → Z → ℝ) (w k t : Z → ℝ) (M : ℝ)
    (pm : 0≤M) (cap : ∀ᵐ z ∂μ,|k z|≤M ∧ |t z|≤M)
    (wi : Integrable (fun z => (w z)^4) μ) (ei : ∀ n,Integrable (fun z => (u n z-w z)^4) μ)
    (err : Tendsto (fun n => ∫ z,(u n z-w z)^4 ∂μ) atTop (𝓝 0)) :
    let flux := fun (i : ℕ) (v : Z → ℝ) z => k z*(v z)^(i+1)/(i+1)+t z*(v z)^i/i
    ∀ i : ℕ,i=1 ∨ i=2 → (∀ n,Integrable (flux i (u n)) μ) → Integrable (flux i w) μ →
      Tendsto (fun n => ∫ z,flux i (u n) z ∂μ) atTop (𝓝 (∫ z,flux i w z ∂μ)) := by
  intro flux i hi ui ii
  let f := fun n z => flux i (u n) z-flux i w z
  have B (n : ℕ) : ∀ᵐ z ∂μ,|f n z|≤M*(|u n z-w z|+|(u n z)^2-(w z)^2|+|(u n z)^3-(w z)^3|) := by
    filter_upwards [cap] with z h
    let x := u n z
    let y := w z
    have H (v b : ℝ) (hb : |b|≤M) : |b*v|≤M*|v| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
    have J (a b : ℝ) (ha : 1≤a) : |b/a|≤|b| := by
      rw [abs_div,abs_of_pos (zero_lt_one.trans_le ha)]
      exact div_le_self (abs_nonneg _) ha
    change |f n z|≤M*(|x-y|+|x^2-y^2|+|x^3-y^3|)
    rcases hi with rfl|rfl
    · have eqn : f n z=(k z*(x^2-y^2))/2+t z*(x-y) := by dsimp [f,flux,x,y]; norm_num; ring
      rw [eqn]
      exact (abs_add_le ..).trans (by nlinarith only [J 2 (k z*(x^2-y^2)) (by norm_num),H (x^2-y^2) _ h.1,H (x-y) _ h.2,mul_nonneg pm (abs_nonneg (x^3-y^3))])
    · have eqn : f n z=(k z*(x^3-y^3))/3+(t z*(x^2-y^2))/2 := by dsimp [f,flux,x,y]; norm_num; ring
      rw [eqn]
      exact (abs_add_le ..).trans (by nlinarith only [J 3 (k z*(x^3-y^3)) (by norm_num),J 2 (t z*(x^2-y^2)) (by norm_num),H (x^3-y^3) _ h.1,H (x^2-y^2) _ h.2,mul_nonneg pm (abs_nonneg (x-y))])
  have out := local_burgers_observables_converge μ u w f M pm wi (fun n => (ui n).sub ii) ei err B
  have R := out.add_const (∫ z,flux i w z ∂μ)
  simpa only [f,integral_sub (ui _) ii,sub_add_cancel,zero_add] using R

end KS.Stability
