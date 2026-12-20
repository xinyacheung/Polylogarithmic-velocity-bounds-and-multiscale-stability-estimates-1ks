import KS.Stability.Estimates.WholeLineWeakFlux
import KS.Stability.PhysicalSpace.HeightLaw

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace KS.Stability

/-- Identify the common linear forcing in every layer with the actual
second derivative of compression, including its sign and normalization. -/
theorem physical_linear_pressure (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    {t : ℝ} (ht : 0 < t) :
    let q := deriv (physicalKSHeightSlope φ hφ t)
    ContDiff ℝ 2 q ∧ ∀ x, physicalKSHeightLinearTerm φ hφ t x = -deriv (deriv q) x - q x := by
  let F := fun x => globalHeightRepresentativeTime φ hφ t x
  have hF : ContDiff ℝ 4 F := (globalHeightRepresentativeTime_classical_properties φ hφ).2.1 t ht
  let J := fun (n : ℕ) x => 2 * (iteratedDeriv n F x).re
  have hd (n : ℕ) (hn : n < 4) : deriv (J n) = J (n+1) := by
    funext x
    have h := (hF.differentiable_iteratedDeriv n (by exact_mod_cast hn) x).hasDerivAt
    exact (hasDerivAt_twiceRe h).deriv.trans (by simp only [J,iteratedDeriv_succ])
  have hq : deriv (physicalKSHeightSlope φ hφ t) = J 2 := hd 1 (by decide)
  dsimp only
  rw [hq]
  constructor
  · have hJ : ContDiff ℝ 2 (iteratedDeriv 2 F) := by
      rw [show (2 : ℕ) = 1+1 by decide, iteratedDeriv_succ, iteratedDeriv_one]
      exact hF.deriv'.deriv'
    exact contDiff_const.mul (Complex.reCLM.contDiff.comp hJ)
  · intro x
    rw [hd 2 (by decide), hd 3 (by decide)]
    dsimp only [physicalKSHeightLinearTerm,J,F]
    rw [Complex.add_re]
    ring


/-- Twice integrating the linear forcing uses only locally absolutely
continuous products. Only q remains inside the signed integral. -/
theorem pressure_two_integrations (q Y : ℝ → ℝ) (hq : ContDiff ℝ 2 q)
    (hY : Differentiable ℝ Y) (h₂ : ∀ᵐ x ∂volume, DifferentiableAt ℝ (deriv Y) x)
    (hYac : ∀ a c, AbsolutelyContinuousOnInterval Y a c)
    (hY₁ac : ∀ a c, AbsolutelyContinuousOnInterval (deriv Y) a c)
    (hqb : MemLp q ∞ volume) (hqb₁ : MemLp (deriv q) ∞ volume)
    (hqb₂ : MemLp (deriv (deriv q)) ∞ volume)
    (hy₀ : MemLp Y 2 volume) (hy₁ : MemLp (deriv Y) 2 volume)
    (hy₂ : MemLp (deriv (deriv Y)) 2 volume) :
    (∫ x, deriv (deriv q) x * (Y x)^2) =
      ∫ x, 2*q x*((deriv Y x)^2+Y x*deriv (deriv Y) x) := by
  let P := deriv Y
  let D := deriv P
  let f := fun x => deriv q x*(Y x)^2 - 2*q x*Y x*P x
  let u := fun x => deriv (deriv q) x*(Y x)^2
  let v := fun x => 2*q x*((P x)^2+Y x*D x)
  have hy_sq := (memLp_two_iff_integrable_sq hy₀.aestronglyMeasurable).mp hy₀
  have hp_sq := (memLp_two_iff_integrable_sq hy₁.aestronglyMeasurable).mp hy₁
  have hu : Integrable u := memLp_one_iff_integrable.mp
    (hqb₂.fun_mul (memLp_one_iff_integrable.mpr hy_sq))
  have hv : Integrable v := memLp_one_iff_integrable.mp
    ((hqb.const_mul 2).fun_mul ((memLp_one_iff_integrable.mpr hp_sq).add (hy₀.fun_mul hy₂)))
  have hf : Integrable f := by
    apply Integrable.sub
    · exact memLp_one_iff_integrable.mp (hqb₁.fun_mul (memLp_one_iff_integrable.mpr hy_sq))
    · exact memLp_one_iff_integrable.mp (((hqb.const_mul 2).fun_mul (r := 2) hy₀).fun_mul hy₁)
  have hq₁ : ContDiff ℝ 1 (deriv q) := hq.deriv'
  have hflux : (∫ x, u x-v x) = 0 := by
    apply whole_line_weak_flux f (fun x => u x-v x) hf (hu.sub hv)
    · intro a c
      have hq0 : ContDiff ℝ 1 q := hq.of_le (by decide)
      have hqa := hq0.contDiffOn.absolutelyContinuousOnInterval (a := a) (b := c)
      have hq₁a := hq₁.contDiffOn.absolutelyContinuousOnInterval (a := a) (b := c)
      have hya := hYac a c
      simpa only [f,P,sq,Pi.sub_def] using
        ((hq₁a.fun_mul (hya.fun_mul hya)).sub (((hqa.const_mul 2).fun_mul hya).fun_mul (hY₁ac a c)))
    · filter_upwards [h₂] with x hx
      have hdq := ((hq.differentiable (by decide)) x).hasDerivAt
      have hdq₁ := ((hq₁.differentiable (by decide)) x).hasDerivAt
      have hdy := (hY x).hasDerivAt
      have he := ((hdq₁.fun_mul (hdy.fun_mul hdy)).sub
        ((((hdq.const_mul 2).fun_mul hdy).fun_mul hx.hasDerivAt))).deriv
      change deriv (fun z => deriv q z*(Y z)^2 - 2*q z*Y z*P z) x = _
      simp only [sq,P] at *
      exact he.trans (by dsimp only [u,v,P,D]; ring)
  rw [integral_sub hu hv] at hflux
  exact sub_eq_zero.mp hflux


/-- The common signed pressure costs only the compression bound after integration.
The flux term z (YP)' integrates to zero on the whole line. -/
theorem pressure_budget_flux (k z Y P D : ℝ) (hl : -z ≤ k) (hu : k ≤ z) :
    k*(P^2+Y*D) + k/2*Y^2 ≤
      z*(P^2+Y*D) + D^2/16 + (1+65*z^2)/4*Y^2 := by
  have ha := mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg P)
  have hb := mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg Y)
  have hc : (k-z)^2 ≤ 4*z^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ k+z by linarith) (show 0 ≤ 3*z-k by linarith)]
  have he := mul_le_mul_of_nonneg_right hc (sq_nonneg Y)
  nlinarith only [ha,hb,he,sq_nonneg (D/4-2*(k-z)*Y),sq_nonneg ((z-1)*Y)]

 end KS.Stability
