import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set

namespace KS.Stability

/-- Finite-interval Cauchy--Schwarz, in the squared form used for the
two free core traces. The null length is included. -/
theorem reference_interval_l1_sq (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b)
    (h₂ : IntervalIntegrable (fun x => (f x)^2) volume a b) :
    (∫ x in a..b, |f x|)^2 ≤ (b-a)*(∫ x in a..b, (f x)^2) := by
  rcases hab.eq_or_lt with h|h
  · subst b
    simp
  let L := b-a
  let I := ∫ x in a..b, |f x|
  let s := I/L
  have hp : 0 < L := sub_pos.mpr h
  have h₁ := hf.abs.const_mul (-(2*s))
  have h₀ : IntervalIntegrable (fun _ : ℝ => s^2) volume a b := intervalIntegrable_const
  have hnon : 0 ≤ ∫ x in a..b, (f x)^2+(-(2*s))*|f x|+s^2 := by
    apply intervalIntegral.integral_nonneg hab
    intro x _
    nlinarith only [sq_nonneg (|f x|-s),sq_abs (f x)]
  rw [intervalIntegral.integral_add (h₂.add h₁) h₀,
    intervalIntegral.integral_add h₂ h₁,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul] at hnon
  change 0 ≤ (∫ x in a..b, (f x)^2)+(-(2*s))*I+L*s^2 at hnon
  have hproduct : L*s=I := by dsimp only [s]; field_simp [hp.ne']
  change I^2 ≤ L*(∫ x in a..b, (f x)^2)
  have H := mul_nonneg hp.le hnon
  calc
    I^2 = (L*s)^2 := by rw [hproduct]
    _ ≤ L*(∫ x in a..b, (f x)^2) := by
      rw [← hproduct] at H
      nlinarith only [H]

/-- Quantitative free traces on a complete real matched core. The
anchor can be an internal point. No endpoint vanishing is used. -/
theorem reference_core_free_trace (P : ℝ → ℝ) {l u ξ : ℝ}
    (hξ : ξ ∈ Icc l u) (hP : AbsolutelyContinuousOnInterval P l u)
    (hD : AbsolutelyContinuousOnInterval (deriv P) l u)
    (hQ : IntervalIntegrable (fun x => (deriv (deriv P) x)^2) volume l u) :
    let L := u-l
    let D := ∫ x in l..u, (deriv (deriv P) x)^2
    ∀ x ∈ Icc l u,
      (deriv P x)^2 ≤ 2*(deriv P ξ)^2+2*L*D ∧
        (P x)^2 ≤ 3*(P ξ)^2+6*L^2*(deriv P ξ)^2+6*L^3*D := by
  dsimp only
  let L := u-l
  let D := ∫ x in l..u, (deriv (deriv P) x)^2
  have hlu : l ≤ u := hξ.1.trans hξ.2
  have hL : 0 ≤ L := sub_nonneg.mpr hlu
  have hD₀ : 0 ≤ D := intervalIntegral.integral_nonneg hlu fun x _ => sq_nonneg _
  have subbox {a b : ℝ} (ha : l ≤ a) (hab : a ≤ b) (hb : b ≤ u) :
      uIcc a b ⊆ uIcc l u := by
    simp only [uIcc_of_le hab,uIcc_of_le hlu]
    exact Icc_subset_Icc ha hb
  have H₁ {a b : ℝ} (ha : l ≤ a) (hab : a ≤ b) (hb : b ≤ u) :
      (deriv P b-deriv P a)^2 ≤ L*D := by
    have H := (hD.mono (subbox ha hab hb)).integral_deriv_eq_sub
    have hp := intervalIntegral.abs_integral_le_integral_abs (f := deriv (deriv P))
      (μ := volume) hab
    have hb₀ : 0 ≤ ∫ x in a..b, |deriv (deriv P) x| :=
      intervalIntegral.integral_nonneg hab fun x _ => abs_nonneg _
    have hs := pow_le_pow_left₀ (abs_nonneg _) hp 2
    rw [sq_abs,H] at hs
    have hi := reference_interval_l1_sq (deriv (deriv P)) hab
      (hD.mono (subbox ha hab hb)).intervalIntegrable_deriv (hQ.mono_set (subbox ha hab hb))
    have hj : (∫ x in a..b, (deriv (deriv P) x)^2) ≤ D := by
      apply intervalIntegral.integral_mono_interval ha hab hb _ hQ
      exact Filter.Eventually.of_forall fun x => sq_nonneg _
    exact (hs.trans hi).trans (mul_le_mul (by dsimp only [L]; linarith) hj
      (intervalIntegral.integral_nonneg hab fun x _ => sq_nonneg _) hL)
  have H₂ (x : ℝ) (hx : x ∈ Icc l u) : (deriv P x)^2 ≤ 2*(deriv P ξ)^2+2*L*D := by
    rcases le_total ξ x with h|h
    · nlinarith only [H₁ hξ.1 h hx.2,sq_nonneg (deriv P x-2*deriv P ξ)]
    · nlinarith only [H₁ hx.1 h hξ.2,sq_nonneg (deriv P x-2*deriv P ξ)]
  let K := 2*(deriv P ξ)^2+2*L*D
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have HD : IntervalIntegrable (fun x => (deriv P x)^2) volume l u :=
    (hD.continuousOn.pow 2).intervalIntegrable
  have H₃ {a b : ℝ} (ha : l ≤ a) (hab : a ≤ b) (hb : b ≤ u) :
      (P b-P a)^2 ≤ L^2*K := by
    have H := (hP.mono (subbox ha hab hb)).integral_deriv_eq_sub
    have hp := intervalIntegral.abs_integral_le_integral_abs (f := deriv P)
      (μ := volume) hab
    have hs := pow_le_pow_left₀ (abs_nonneg _) hp 2
    rw [sq_abs,H] at hs
    have hi := reference_interval_l1_sq (deriv P) hab
      (hP.mono (subbox ha hab hb)).intervalIntegrable_deriv (HD.mono_set (subbox ha hab hb))
    have hsub : (∫ x in a..b, (deriv P x)^2) ≤ K*(b-a) := by
      have hh := intervalIntegral.integral_mono_on hab (HD.mono_set (subbox ha hab hb))
        (intervalIntegrable_const (c := K)) (fun x hx => H₂ x ⟨ha.trans hx.1,hx.2.trans hb⟩)
      rwa [intervalIntegral.integral_const,smul_eq_mul,mul_comm (b-a) K] at hh
    calc
      _ ≤ (b-a)*(∫ x in a..b, (deriv P x)^2) := hs.trans hi
      _ ≤ (b-a)*(K*(b-a)) := mul_le_mul_of_nonneg_left hsub (sub_nonneg.mpr hab)
      _ = (b-a)^2*K := by ring
      _ ≤ L^2*K := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (sub_nonneg.mpr hab) (by dsimp only [L]; linarith) 2) hK
  intro x hx
  refine ⟨H₂ x hx,?_⟩
  have H : (P x-P ξ)^2 ≤ L^2*K := by
    rcases le_total ξ x with h|h
    · exact H₃ hξ.1 h hx.2
    · nlinarith only [H₃ hx.1 h hξ.2]
  dsimp only [K] at H
  nlinarith only [H,sq_nonneg (P x-2*P ξ),sq_nonneg (P ξ),mul_nonneg (sq_nonneg L) (sq_nonneg (deriv P ξ)),
    mul_nonneg (pow_nonneg hL 3) hD₀]


end KS.Stability
