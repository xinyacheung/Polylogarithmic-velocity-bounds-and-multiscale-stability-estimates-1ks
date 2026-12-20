import KS.Stability.Localization.LateBoxMasses
open Set MeasureTheory Filter
namespace KS.Stability
/-- On a finite test box the cubic entropy flux is integrable using the
fourth moment alone; the limiting field need not be bounded. -/
theorem local_burgers_test_integrable {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (v k t : Z → ℝ) (M : ℝ)
    (me : AEStronglyMeasurable v μ) (mk : AEStronglyMeasurable k μ) (mt : AEStronglyMeasurable t μ)
    (vi : Integrable (fun z => (v z)^4) μ) (hM : 0≤M)
    (cap : ∀ᵐ z ∂μ,|k z|≤M ∧ |t z|≤M) (i : ℕ) (hi : i=1 ∨ i=2) :
    Integrable (fun z => k z*(v z)^(i+1)/(i+1)+t z*(v z)^i/i) μ := by
  let A := fun z => 1+(v z)^4
  have IA : Integrable A μ := (integrable_const 1).add vi
  have PP (x : ℝ) (j : ℕ) (hj : j≤4) : |x^j|≤1+x^4 := by
    rw [abs_pow]
    rcases le_or_gt |x| 1 with h|h
    · have P := pow_le_pow_left₀ (abs_nonneg x) h j
      rw [one_pow] at P; linarith only [P,show 0≤x^4 by positivity]
    · have P := pow_le_pow_right₀ h.le hj
      rw [←abs_pow x 4,abs_of_nonneg (by positivity : 0≤x^4)] at P; linarith only [P]
  apply (IA.const_mul (2*M)).mono' (by simp only [div_eq_mul_inv]; exact ((mk.mul (me.pow _)).mul aestronglyMeasurable_const).add ((mt.mul (me.pow _)).mul aestronglyMeasurable_const))
  filter_upwards [cap] with z h
  have part (b : ℝ) (hb : |b|≤M) (j : ℕ) (jp : 1≤(j:ℝ)) (hj : j≤4) :
      |b*(v z)^j/(j:ℝ)|≤M*A z := by
    rw [abs_div,abs_of_pos (zero_lt_one.trans_le jp)]
    apply (div_le_self (abs_nonneg _) jp).trans
    rw [abs_mul]
    exact mul_le_mul hb (PP _ _ hj) (abs_nonneg _) hM
  change |k z*(v z)^(i+1)/(i+1)+t z*(v z)^i/i|≤(2*M)*A z
  apply (abs_add_le ..).trans
  have H := part (k z) h.1 (i+1) (by exact_mod_cast Nat.succ_pos i) (by omega)
  have J := part (t z) h.2 i (by rcases hi with rfl|rfl <;> norm_num) (by omega)
  push_cast at H; linarith only [H,J]
end KS.Stability


