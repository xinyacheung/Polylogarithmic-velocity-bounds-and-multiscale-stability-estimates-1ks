import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

open Set Filter MeasureTheory
open scoped NNReal Topology

namespace KS.Stability

/-- Gronwall with an integrable physical rate. The exponential contains
the time integral of that rate, with no fixed loss per window. -/
theorem accumulated_constant (f r : ℝ → ℝ) (A : ℝ) {a b : ℝ} (hab : a ≤ b)
    (hr : IntervalIntegrable r volume a b)
    (hprod : IntervalIntegrable (fun t => r t*f t) volume a b)
    (hr₀ : ∀ᵐ t : ℝ, 0 ≤ r t)
    (hf : ∀ t ∈ Icc a b, f t ≤ A + ∫ u in a..t, r u*f u) :
    f b ≤ A*Real.exp (∫ t in a..b, r t) := by
  let R := fun t => ∫ u in a..t, r u
  let F := fun t => A + ∫ u in a..t, r u*f u
  let G := fun t => Real.exp (-R t)*F t
  have haa : a ∈ uIcc a b := by rw [uIcc_of_le hab]; exact ⟨le_rfl,hab⟩
  have hR : AbsolutelyContinuousOnInterval R a b := hr.absolutelyContinuousOnInterval_intervalIntegral haa
  have hF : AbsolutelyContinuousOnInterval F a b :=
    ((LipschitzWith.const (α := ℝ) (A)).lipschitzOnWith.absolutelyContinuousOnInterval).add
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
    have hD₂ : HasDerivAt F (r t*f t) t := (h₂ hta a haa).const_add (A)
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
  have hGa : G a = A := by simp [G,R,F]
  rw [hGa] at hdec
  have hfb : f b ≤ F b := hf b ⟨hab,le_rfl⟩
  have hmul := mul_le_mul_of_nonneg_left hfb (Real.exp_nonneg (-R b))
  have H := mul_le_mul_of_nonneg_right (hmul.trans hdec) (Real.exp_nonneg (R b))
  have heq : Real.exp (-R b)*Real.exp (R b) = 1 := by
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  rwa [show Real.exp (-R b)*f b*Real.exp (R b) = (Real.exp (-R b)*Real.exp (R b))*f b by ring,
    heq,one_mul] at H


/-- Bound a receiving projection from integrated localized energy for a single
source. The additive far-clock charge is proportional to the window cost. -/
theorem near_from_split_energy (E r : ℝ → ℝ) {a t : ℝ} (hat : a ≤ t)
    (w v D L g m y : ℝ) (hw : 0 < w) (hm : 0 ≤ m) (hy : 0 ≤ y)
    (hA : 0 ≤ v+D*g) (hr : IntervalIntegrable r volume a t)
    (hp : IntervalIntegrable (fun u => r u*E u) volume a t)
    (hr₀ : ∀ᵐ u : ℝ, 0 ≤ r u)
    (hclock : (∫ u in a..t, r u) ≤ L*g)
    (hS : ∀ z ∈ Icc a t, E z ≤ v*m^2 + D*g*m^2 + ∫ u in a..z, r u*E u)
    (hrec : w*y^2 ≤ E t) :
    y ≤ Real.sqrt (((v+D*g)/w)*Real.exp (L*g))*m := by
  have H := accumulated_constant E r ((v+D*g)*m^2) hat hr hp hr₀
    (fun z hz => by simpa only [add_mul] using hS z hz)
  have HB := H.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hclock)
    (mul_nonneg hA (sq_nonneg m)))
  let A := ((v+D*g)/w)*Real.exp (L*g)
  have hAn : 0 ≤ A := mul_nonneg (div_nonneg hA hw.le) (Real.exp_nonneg _)
  have hsq : y^2 ≤ A*m^2 := by
    have hh := (le_div_iff₀ hw).mpr (by simpa only [mul_comm w] using hrec.trans HB)
    dsimp [A]
    convert hh using 1; ring
  have he : (Real.sqrt A*m)^2 = A*m^2 := by rw [mul_pow,Real.sq_sqrt hAn]
  change y ≤ Real.sqrt A*m
  exact (sq_le_sq₀ hy (mul_nonneg (Real.sqrt_nonneg A) hm)).mp (hsq.trans_eq he.symm)

end KS.Stability
