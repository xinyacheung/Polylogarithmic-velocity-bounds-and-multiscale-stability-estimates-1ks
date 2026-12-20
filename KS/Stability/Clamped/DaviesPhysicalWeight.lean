import KS.Stability.Clamped.DaviesSigmoid
import KS.Stability.Clamped.DaviesPhysicalSlice

open Set MeasureTheory SchwartzMap
open scoped NNReal
namespace KS.Stability

/-- Receiver-weighted energy of the true cut primitive. Both orientations
and all centers have the same explicit fourth-order growth coefficient. -/
theorem davies_physical_weight (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) (p : H1) (P : C(TimeInterval T,H1))
    (hP : IsPhysicalLinearizedHeight φ hφ s T p P) (ρ : Schwartz)
    (hc : HasCompactSupport (ρ : ℝ → ℂ)) (hr : ∀ x, (ρ x).im = 0)
    (t : TimeInterval T) (ht : 0 < (t : ℝ)) (m z Q : ℝ) (hm : 1 ≤ |m|)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 4 χ) {a b : ℝ} (hab : a ≤ b)
    (ha : χ a = 0) (hb : χ b = 0) (ha' : deriv χ a = 0) (hb' : deriv χ b = 0)
    (hM : ∀ x ∈ Icc a b, |physicalKSHeightSlope φ hφ ((s : ℝ)+t) x| ≤ |m|^3)
    (hQ : ∀ x ∈ Icc a b, |deriv (physicalKSHeightSlope φ hφ ((s : ℝ)+t)) x| ≤ Q * |m|^4) :
    let τ := (s : ℝ)+(t : ℝ)
    let w := daviesWeight m z
    let V := linearizedHeightRegularizedValue φ hφ s T p P (centeredLinearizedHeightKernel ρ) τ
    let U := physicalKSHeightSlope φ hφ τ
    let Y := fun x => χ x*V x
    let S := fun x => χ x*(linearizedHeightWeakRHS φ hφ s T P (centeredLinearizedHeightKernel ρ x) t).re
    let E := fun x => linearizedHeightCutoffSource χ V U x +
      χ x*centeredLinearizedHeightDriftError ρ U (fun y => (h1D1 (P t) y).re) x
    (∫ x in a..b, w x*Y x*S x)+(∫ x in a..b, w x*(iteratedDeriv 2 Y x)^2)/2 ≤
      ((53+Q)/2)*m^4*(∫ x in a..b, w x*(Y x)^2) + ∫ x in a..b, w x*Y x*E x := by
  intro τ w V U Y S E
  obtain ⟨hw,hwj⟩ := davies_weight_caps m z
  have hφ₄ := (globalHeightRepresentativeTime_spatial_and_timePDE φ hφ τ (add_pos_of_pos_of_nonneg hs t.property.1)).1
  have hφ₃ : ContDiff ℝ 3 (deriv (fun x => globalHeightRepresentativeTime φ hφ τ x)) := hφ₄.deriv'
  have hU : ContDiff ℝ 1 U := by
    unfold U physicalKSHeightSlope
    rw [iteratedDeriv_one]
    exact contDiff_const.mul (Complex.reCLM.contDiff.comp (hφ₃.of_le (by decide)))
  have he₂ : |m|^2 = m^2 := sq_abs m
  have he₄ : |m|^4 = m^4 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,he₂]
  let B := (1+Q+9+1)*m^4/2
  have H (x : ℝ) (hx : x ∈ Icc a b) := davies_scaled_caps w U
    (hw.differentiable (by decide)) (hU.differentiable (by decide)) hm (A₂ := 1) (by norm_num)
    (hwj x).1.le (A₁ := 1) (A₄ := 9) (by simpa using (hwj x).2.2.1)
    (by simpa [he₂] using (hwj x).2.2.2.1) (by simpa [he₄] using (hwj x).2.2.2.2)
    (hM x hx) (hQ x hx)
  have hK : 0 < 3*m^2 := by nlinarith only [sq_abs m,one_le_pow₀ hm (n := 2)]
  have Hb (x : ℝ) (hx : x ∈ Icc a b) :
      deriv (w*U) x-iteratedDeriv 4 w x-iteratedDeriv 2 w x ≤ 2*B*w x := by
    dsimp [B]; rw [he₄] at H; linarith only [(H x hx).2]
  have HS := davies_physical_slice φ hφ s T hs p P hP ρ hc hr t ht w χ hw hχ hab hK ha hb ha' hb'
    (fun x _ => (hwj x).1.le) (fun x _ => (hwj x).2.2.1)
    (fun x hx => by simpa only [he₂,show (1+2*1:ℝ)=3 by norm_num] using (H x hx).1) Hb
  change _ ≤ (3*m^2*(2*(3*m^2)+|m|^2)+B)*_ + _ at HS
  rw [he₂,show 3*m^2*(2*(3*m^2)+m^2)+B = ((53+Q)/2)*m^4 by dsimp [B]; ring] at HS
  exact HS

end KS.Stability