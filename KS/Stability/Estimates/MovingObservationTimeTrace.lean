import KS.Stability.FiniteIntervals.ObserverActualTimeTrace

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology

namespace KS.Stability

private theorem absCont_exp_mul_real {f : ℝ → ℝ} {a c : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a c) (k : ℝ) :
    AbsolutelyContinuousOnInterval (fun r => Real.exp (k * f r)) a c := by
  obtain ⟨B, hB⟩ := isCompact_uIcc.bddAbove_image hf.continuousOn.norm
    (f := fun t => ‖f t‖) (K := uIcc a c)
  let K : ℝ≥0 := ⟨|k| * Real.exp (|k| * max 0 B), by positivity⟩
  have hm : MapsTo f (uIcc a c) (Icc (-max 0 B) (max 0 B)) := by
    intro t ht
    apply abs_le.mp
    simpa only [Real.norm_eq_abs] using
      (hB (mem_image_of_mem _ ht)).trans (le_max_right 0 B)
  have he : LipschitzOnWith K (fun y : ℝ => Real.exp (k * y)) (Icc (-max 0 B) (max 0 B)) := by
    have hd (y : ℝ) : HasDerivAt (fun z : ℝ => Real.exp (k * z)) (Real.exp (k * y) * k) y :=
      by simpa only [id_eq, mul_one] using ((hasDerivAt_id y).const_mul k).exp
    apply (convex_Icc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun y _ => (hd y).hasDerivWithinAt)
    intro y hy
    have h := abs_le.mpr hy
    have hk : k * y ≤ |k| * max 0 B := calc
      _ ≤ |k * y| := le_abs_self _
      _ = |k| * |y| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    have hnorm : ‖Real.exp (k * y) * k‖ ≤ (K : ℝ) := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hk) (abs_nonneg _)
    exact_mod_cast hnorm
  exact he.comp_absolutelyContinuousOnInterval hm hf

/-- The same quadratic trace law applies to a moving observation whose
time derivative is verified on the interior of a closed real subwindow. -/
theorem weighted_sq_time_trace_of_local_derivatives {a b : ℝ} (hab : a ≤ b)
    (A V V₁ : ℝ → ℝ) {K : NNReal} (hA : LipschitzOnWith K A (Icc a b))
    (hV : AbsolutelyContinuousOnInterval V a b)
    (hD : ∀ t ∈ Ioo a b, HasDerivAt V (V₁ t) t) :
    let Y := fun t => Real.exp (-A t)*V t
    let F := fun t => Real.exp (-A t)*Y t*V₁ t-deriv A t*(Y t)^2
    IntervalIntegrable F volume a b ∧
      (∫ t in a..b,F t) = (Y b)^2/2-(Y a)^2/2 := by
  dsimp only
  let Y := fun t => Real.exp (-A t)*V t
  let E := fun t => (Y t)^2/2
  let F := fun t => Real.exp (-A t)*Y t*V₁ t-deriv A t*(Y t)^2
  have hAb : LipschitzOnWith K A (uIcc a b) := by rwa [uIcc_of_le hab]
  have hw : AbsolutelyContinuousOnInterval (fun t => Real.exp (-A t)) a b := by
    simpa only [neg_one_mul] using absCont_exp_mul_real hAb.absolutelyContinuousOnInterval (-1)
  have hY : AbsolutelyContinuousOnInterval Y a b := hw.fun_mul hV
  have hE : AbsolutelyContinuousOnInterval E a b := by
    simpa only [E,pow_two,div_eq_mul_inv] using
      (hY.fun_mul hY).fun_mul
        (LipschitzWith.const (α := ℝ) ((2 : ℝ)⁻¹)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hb : ∀ᵐ t : ℝ, t ≠ b := by
    apply ae_iff.mpr
    classical
    simpa only [not_not,ofPred_eq_eq_singleton] using measure_singleton (μ := (volume : Measure ℝ)) b
  have hIdent : ∀ᵐ t : ℝ, t ∈ uIoc a b → deriv E t = F t := by
    filter_upwards [hA.ae_differentiableWithinAt_of_mem_real,hb] with t ht htne hti
    rw [uIoc_of_le hab] at hti
    have hti' : t ∈ Ioo a b := ⟨hti.1,lt_of_le_of_ne hti.2 htne⟩
    have hDiff := (ht ⟨hti'.1.le,hti'.2.le⟩).differentiableAt (Icc_mem_nhds hti'.1 hti'.2)
    have H := ((((hDiff.hasDerivAt.neg.exp).mul (hD t hti')).pow 2).div_const 2).deriv
    change deriv E t = _ at H
    rw [H]
    simp only [F,Y,Pi.mul_apply,Pi.neg_apply]
    ring
  refine ⟨hE.intervalIntegrable_deriv.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 hIdent),?_⟩
  exact (intervalIntegral.integral_congr_ae hIdent).symm.trans hE.integral_deriv_eq_sub


end KS.Stability
