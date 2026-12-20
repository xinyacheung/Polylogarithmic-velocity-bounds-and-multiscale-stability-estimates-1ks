import KS.Stability.PhysicalSpace.SlopeOuterCutoff
import KS.Stability.PhysicalSpace.SlopeFixedFlux

open Set MeasureTheory SchwartzMap
namespace KS.Stability

/-- At fixed kernel and velocity cap the actual spatial-cutoff error is
uniform over the entire L² ball, with no tail assumptions on the inputs. -/
theorem slope_outer_slice_on (ρ : Schwartz) (hc : HasCompactSupport (ρ : ℝ → ℂ)) (M : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (R : ℝ) (_ : 1 ≤ R) (U w : ℝ → ℝ)
      (_ : Continuous U) (_ : ∀ x, |U x| ≤ M) (_ : ∀ x, |w x| ≤ 1) (z : L2) (Ω : Set ℝ),
      let χ := physicalLinearizedHeightCutoff R
      let V := conservative_convolution z ρ
      let F := conservative_convolution (fun y => (U y : ℂ)*z y) ρ
      let E := fun x => w x*(χ x*V x)*linearizedHeightCutoffSource χ V 0 x +
        w x*(χ x*V x)*deriv χ x*F x
      (∫ x in Ω, |E x|) ≤ B/R*‖z‖^2 := by
  obtain ⟨A,hA,hA'⟩ := slope_outer_cutoff_cap
  choose D hD hjet using slope_fixed_kernel_sq ρ hc
  obtain ⟨K,hK,hflux⟩ := flux_fixed_kernel_sq ρ hc
  let L := D 0+D 1+D 2+D 3+K*M^2
  have hL : 0 ≤ L := add_nonneg (add_nonneg (add_nonneg (add_nonneg (hD 0) (hD 1)) (hD 2)) (hD 3)) (mul_nonneg hK (sq_nonneg _))
  refine ⟨A*L,mul_nonneg hA hL,?_⟩
  intro R hR U w hu hM hw z Ω χ V F E
  let J := fun n x => (iteratedDeriv n V x)^2
  let W := fun x => J 0 x+J 1 x+J 2 x+J 3 x+(F x)^2
  have hi (n : ℕ) : Integrable (J n) volume := (hjet n z).1
  have hj (n : ℕ) : (∫ x, J n x) ≤ D n*‖z‖^2 := (hjet n z).2
  have hf := hflux U M hu hM z
  have hW : Integrable W volume := ((((hi 0).add (hi 1)).add (hi 2)).add (hi 3)).add hf.1
  have hIW : (∫ x, W x) ≤ L*‖z‖^2 := by
    dsimp only [W]
    rw [integral_add (f := fun x => J 0 x+J 1 x+J 2 x+J 3 x) (g := fun x => (F x)^2) ((((hi 0).add (hi 1)).add (hi 2)).add (hi 3)) hf.1,
      integral_add (f := fun x => J 0 x+J 1 x+J 2 x) (((hi 0).add (hi 1)).add (hi 2)) (hi 3),
      integral_add (f := fun x => J 0 x+J 1 x) ((hi 0).add (hi 1)) (hi 2),integral_add (hi 0) (hi 1)]
    change _ ≤ (D 0+D 1+D 2+D 3+K*M^2)*‖z‖^2
    have Hf : (∫ x,(F x)^2) ≤ K*(M^2*‖z‖^2) := hf.2
    linarith only [hj 0,hj 1,hj 2,hj 3,Hf]
  have hpt (x : ℝ) : |E x| ≤ (A/R)*W x := by
    simpa only [E,W,J,iteratedDeriv_zero,iteratedDeriv_one] using hA' R x V F w hR (hw x)
  have hnon (x : ℝ) : 0 ≤ (A/R)*W x := by dsimp [W,J]; positivity
  have he := integral_mono_of_nonneg (μ := volume.restrict Ω) (.of_forall fun x => abs_nonneg (E x)) (hW.const_mul (A/R)).integrableOn (.of_forall hpt)
  have he := he.trans (setIntegral_le_integral (hW.const_mul (A/R)) (.of_forall hnon))
  rw [integral_const_mul] at he
  exact he.trans ((mul_le_mul_of_nonneg_left hIW (div_nonneg hA (zero_le_one.trans hR))).trans_eq (by ring))

theorem slope_outer_slice (ρ : Schwartz) (hc : HasCompactSupport (ρ : ℝ → ℂ)) (M : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (R : ℝ) (_ : 1 ≤ R) (U w : ℝ → ℝ)
      (_ : Continuous U) (_ : ∀ x, |U x| ≤ M) (_ : ∀ x, |w x| ≤ 1) (z : L2),
      let χ := physicalLinearizedHeightCutoff R
      let V := conservative_convolution z ρ
      let F := conservative_convolution (fun y => (U y : ℂ)*z y) ρ
      let E := fun x => w x*(χ x*V x)*linearizedHeightCutoffSource χ V 0 x +
        w x*(χ x*V x)*deriv χ x*F x
      (∫ x, |E x|) ≤ B/R*‖z‖^2 := by
  obtain ⟨B,hB,H⟩ := slope_outer_slice_on ρ hc M
  refine ⟨B,hB,?_⟩
  intro R hR U w hu hM hw z
  simpa only [Measure.restrict_univ] using H R hR U w hu hM hw z univ

end KS.Stability
