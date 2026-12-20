import KS.Stability.Estimates.PressureFlux

open Set Filter MeasureTheory
open scoped ENNReal

namespace KS.Stability

/-- Integrated common forcing. No derivatives of compression occur in the bound. -/
theorem supported_integrated_pressure (q Y : ℝ → ℝ) (θ z : ℝ) (hq : ContDiff ℝ 2 q)
    (hz : ∀ᵐ x ∂volume, (Y x≠0 ∨ deriv Y x≠0) → -z ≤ θ*q x ∧ θ*q x ≤ z)
    (hY : Differentiable ℝ Y) (h₂ : ∀ᵐ x ∂volume, DifferentiableAt ℝ (deriv Y) x)
    (hYac : ∀ a c, AbsolutelyContinuousOnInterval Y a c)
    (hY₁ac : ∀ a c, AbsolutelyContinuousOnInterval (deriv Y) a c)
    (hqb : MemLp q ∞ volume) (hqb₁ : MemLp (deriv q) ∞ volume)
    (hqb₂ : MemLp (deriv (deriv q)) ∞ volume)
    (hy₀ : MemLp Y 2 volume) (hy₁ : MemLp (deriv Y) 2 volume)
    (hy₂ : MemLp (deriv (deriv Y)) 2 volume) :
    (θ/2)*(∫ x, deriv (deriv q) x*(Y x)^2) + (θ/2)*(∫ x, q x*(Y x)^2) ≤
      (∫ x, (deriv (deriv Y) x)^2)/16 + (1+65*z^2)/4*(∫ x, (Y x)^2) := by
  let P := deriv Y
  let D := deriv P
  let d := fun x => (P x)^2+Y x*D x
  have hs {u : ℝ → ℝ} (h : MemLp u 2 volume) : Integrable (fun x => (u x)^2) volume :=
    (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h
  have hd : Integrable d := (hs hy₁).add (memLp_one_iff_integrable.mp (hy₀.fun_mul hy₂))
  have hflux : (∫ x, d x) = 0 := by
    apply whole_line_weak_flux (fun x => Y x*P x) d
      (memLp_one_iff_integrable.mp (hy₀.fun_mul hy₁)) hd
    · exact fun a c => (hYac a c).fun_mul (hY₁ac a c)
    · filter_upwards [h₂] with x hx
      change deriv (Y * deriv Y) x = _
      rw [(((hY x).hasDerivAt).mul hx.hasDerivAt).deriv]
      dsimp only [d,P,D,Pi.mul_apply]
      ring
  let u := fun x => 2*q x*d x
  let v := fun x => q x*(Y x)^2
  have hu : Integrable u := memLp_one_iff_integrable.mp
    ((hqb.const_mul 2).fun_mul (memLp_one_iff_integrable.mpr hd))
  have hv : Integrable v := memLp_one_iff_integrable.mp
    (hqb.fun_mul (memLp_one_iff_integrable.mpr (hs hy₀)))
  have ht := pressure_two_integrations q Y hq hY h₂ hYac hY₁ac hqb hqb₁ hqb₂ hy₀ hy₁ hy₂
  change (∫ x, deriv (deriv q) x*(Y x)^2) = ∫ x, u x at ht
  rw [ht]
  let b := (1+65*z^2)/4
  have hpt : ∀ᵐ x ∂volume, (θ/2)*u x + (θ/2)*v x ≤
      z*d x+(1/16 : ℝ)*(D x)^2+b*(Y x)^2 := by
    filter_upwards [hz] with x hx
    by_cases active : Y x≠0 ∨ deriv Y x≠0
    · obtain ⟨hl,hr⟩ := hx active
      have H := pressure_budget_flux (θ*q x) z (Y x) (P x) (D x) hl hr
      dsimp only [u,v,d,b]
      linarith only [H]
    · push Not at active
      simp only [u,v,d,P,active.1,active.2,zero_pow (by decide : 2≠0),zero_mul,mul_zero,add_zero,zero_add]
      positivity
  have hL := (hu.const_mul (θ/2)).add (hv.const_mul (θ/2))
  have hR := ((hd.const_mul z).add ((hs hy₂).const_mul (1/16 : ℝ))).add ((hs hy₀).const_mul b)
  have H := integral_mono_ae hL hR hpt
  change (∫ x, (θ/2)*u x+(θ/2)*v x) ≤ ∫ x, z*d x+(1/16 : ℝ)*(D x)^2+b*(Y x)^2 at H
  rw [integral_add (hu.const_mul _) (hv.const_mul _),
    integral_add (f := fun x => z*d x+(1/16 : ℝ)*(D x)^2) ((hd.const_mul _).add ((hs hy₂).const_mul _)) ((hs hy₀).const_mul _),
    integral_add (hd.const_mul _) ((hs hy₂).const_mul _)] at H
  simp only [integral_const_mul,hflux,mul_zero,zero_add] at H
  dsimp only [b,D,P,v] at H
  linarith only [H]


end KS.Stability
