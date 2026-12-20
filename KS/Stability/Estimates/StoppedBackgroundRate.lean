import KS.Stability.Estimates.UniformLongTangent
import KS.Stability.Estimates.StoppedAmplitude
open Set MeasureTheory
open scoped NNReal
namespace KS.Stability

theorem one_off_log_amplitude (D : ℝ) (hD : 0 ≤ D) (p : ℕ) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ t M : ℝ, 0 ≤ t → 0 ≤ M → M ≤ D*(1+Real.log (2+t)) → M^p ≤ J*(1+t) := by
  let J := 2*D^p*(p.factorial:ℝ)*Real.exp 1
  refine ⟨J,by dsimp [J]; positivity,?_⟩
  intro t M ht hM hd
  let x := 1+Real.log (2+t)
  have hx : 0 ≤ x := add_nonneg zero_le_one (Real.log_nonneg (by linarith))
  have hf : 0 < (p.factorial:ℝ) := by positivity
  have H := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp x hx p)
  have he : Real.exp x=Real.exp 1*(2+t) := by dsimp [x]; rw [Real.exp_add,Real.exp_log (by linarith)]
  rw [he] at H
  have hm := pow_le_pow_left₀ hM hd p
  rw [mul_pow] at hm
  have h := hm.trans (mul_le_mul_of_nonneg_left H (pow_nonneg hD _))
  refine h.trans ?_
  dsimp only [J]
  nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hD p) hf.le) (Real.exp_pos 1).le) ht]

/-- End-of-proof consumer for the original stopped-amplitude induction.
Fixed powers of the root amplitude are charged only once. -/
theorem primitive_rate_from_stopped_background
    (R : ℝ≥0) (m g D κ a K Bstar A L : ℝ) (p : ℕ)
    (hm : 1 < m) (hg : 0 < g ∧ g < 1) (hκ : 0 ≤ κ) (ha : 0 ≤ a)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hL : 0 ≤ L) (hbudget : 4+κ < D*g)
    (H : ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ), ‖h1D1 φ‖ ≤ (R:ℝ) →
      ∀ (T : ℝ≥0) (r : TimeInterval T), ∃ (M : ℝ) (B : ℕ → ℝ),
      1 ≤ M ∧ M ≤ A*(1+Real.log (2+r.val)) ∧
      (∀ i, m ≤ scaleAmplitude M g i → B i ≤ B (i+1)+K*(
        (scaleAmplitude M g i)^(-(D-κ))+
        (scaleAmplitude M g i)^(-(g*D-κ-(1-g)*(4/3-a)))+
        (scaleAmplitude M g i)^(-(g*(D-κ)-4/3)))) ∧
      (∀ i, scaleAmplitude M g i < m → B i ≤ Bstar) ∧
      (∀ (V : H1) (P : C(TimeInterval T,H1)), IsPhysicalLinearizedHeight φ hφ 2 T V P →
        (∃ l u : ℝ, ∀ᵐ x ∂volume, x ∉ Icc l u → h1ToL2 V x=0) →
        ‖h1ToL2 (P r)‖ ≤ Real.exp (L*(1+M^p)+B 0*r.val)*‖h1ToL2 V‖)) :
    ∃ b γ : ℝ, 0 ≤ b ∧ 0 ≤ γ ∧ PrimitiveRate R b γ := by
  obtain ⟨J,hJ,hpoly⟩ := one_off_log_amplitude A hA p
  let ε := min (D-κ) (min (g*D-κ-(1-g)*(4/3-a)) (g*(D-κ)-4/3))
  let Z := Bstar+3*K*m^(-ε)/(1-m^(-ε*g))
  let γ := L*J+max 0 Z
  refine ⟨Real.exp (L*(1+J)),γ,(Real.exp_pos _).le,add_nonneg (mul_nonneg hL hJ) (le_max_left ..),?_⟩
  intro φ hφ hR T r V P hp hc
  obtain ⟨M,B,hM,hlog,hstep,hstop,hroot⟩ := H φ hφ hR T r
  have h₀ : B 0 ≤ Z := stopped_scale_rate_bound_of_stopped_amplitude B hM hm hg hκ ha hK hbudget hstep hstop
  have hcost := hpoly r.val M r.property.1 (zero_le_one.trans hM) hlog
  refine (hroot V P hp hc).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  dsimp only [γ]
  linarith only [mul_le_mul_of_nonneg_left hcost hL,mul_le_mul_of_nonneg_right (h₀.trans (le_max_right 0 Z)) r.property.1]

end KS.Stability