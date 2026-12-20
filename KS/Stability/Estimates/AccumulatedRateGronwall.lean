import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

open Set Filter MeasureTheory
open scoped NNReal Topology

namespace KS.Stability

/-- Gronwall with an integrable physical rate. The exponential contains
the time integral of that rate, with no fixed loss per window. -/
theorem accumulated_rate_gronwall (f r : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hr : IntervalIntegrable r volume a b)
    (hprod : IntervalIntegrable (fun t => r t*f t) volume a b)
    (hr₀ : ∀ᵐ t : ℝ, 0 ≤ r t)
    (hf : ∀ t ∈ Icc a b, f t ≤ f a + ∫ u in a..t, r u*f u) :
    f b ≤ f a*Real.exp (∫ t in a..b, r t) := by
  let R := fun t => ∫ u in a..t, r u
  let F := fun t => f a + ∫ u in a..t, r u*f u
  let G := fun t => Real.exp (-R t)*F t
  have haa : a ∈ uIcc a b := by rw [uIcc_of_le hab]; exact ⟨le_rfl,hab⟩
  have hR : AbsolutelyContinuousOnInterval R a b := hr.absolutelyContinuousOnInterval_intervalIntegral haa
  have hF : AbsolutelyContinuousOnInterval F a b :=
    ((LipschitzWith.const (α := ℝ) (f a)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hprod.absolutelyContinuousOnInterval_intervalIntegral haa)
  have hx (x : ℝ) : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
    have H : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id x).neg
    simpa only [mul_neg,mul_one] using H.exp
  have he : LipschitzOnWith 1 (fun y : ℝ => Real.exp (-y)) (Ici 0) := by
    apply (convex_Ici _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun x _ => (hx x).hasDerivWithinAt)
    intro x hx₀
    have h : ‖-Real.exp (-x)‖ ≤ 1 := by
      rw [norm_neg,Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx₀)
    exact_mod_cast h
  have hMap : MapsTo R (uIcc a b) (Ici 0) := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact intervalIntegral.integral_nonneg_of_ae_restrict hx.1 (ae_restrict_of_ae hr₀)
  have hG : AbsolutelyContinuousOnInterval G a b :=
    (he.comp_absolutelyContinuousOnInterval hMap hR).fun_mul hF
  have ht : ∀ᵐ t ∂(volume.restrict (Ioc a b)), deriv G t ≤ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae hr.ae_hasDerivAt_integral,ae_restrict_of_ae hprod.ae_hasDerivAt_integral,
      ae_restrict_of_ae hr₀] with t ht h₁ h₂ h₀
    have hta : t ∈ uIcc a b := by rw [uIcc_of_le hab]; exact ⟨ht.1.le,ht.2⟩
    have hD₁ : HasDerivAt R (r t) t := h₁ hta a haa
    have hD₂ : HasDerivAt F (r t*f t) t := (h₂ hta a haa).const_add (f a)
    have hD := ((hD₁.neg.exp).fun_mul hD₂).deriv
    change deriv G t = Real.exp (-R t)*(-r t)*F t + Real.exp (-R t)*(r t*f t) at hD
    rw [hD]
    have hsign : 0 ≤ Real.exp (-R t)*r t*(F t-f t) :=
      mul_nonneg (mul_nonneg (Real.exp_nonneg _) h₀) (sub_nonneg.mpr (hf t ⟨ht.1.le,ht.2⟩))
    change _ ≤ 0
    nlinarith only [hsign]
  have hdec : G b ≤ G a := by
    have hg := hG.integral_deriv_eq_sub
    have hn : (∫ t in a..b, deriv G t) ≤ 0 := by
      rw [intervalIntegral.integral_of_le hab]
      exact integral_nonpos_of_ae ht
    linarith only [hg,hn]
  have hGa : G a = f a := by simp [G,R,F]
  rw [hGa] at hdec
  have hfb : f b ≤ F b := hf b ⟨hab,le_rfl⟩
  have hmul := mul_le_mul_of_nonneg_left hfb (Real.exp_nonneg (-R b))
  have H := mul_le_mul_of_nonneg_right (hmul.trans hdec) (Real.exp_nonneg (R b))
  have heq : Real.exp (-R b)*Real.exp (R b) = 1 := by
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  rwa [show Real.exp (-R b)*f b*Real.exp (R b) = (Real.exp (-R b)*Real.exp (R b))*f b by ring,
    heq,one_mul] at H


end KS.Stability