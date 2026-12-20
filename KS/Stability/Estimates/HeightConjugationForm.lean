import KS.Stability.Estimates.HeightWeightChain

open Set Filter MeasureTheory
open scoped NNReal Topology

namespace KS.Stability

/-- A signed-weight product and its first derivative are absolutely continuous on compact intervals. -/
theorem exp_weight_mul_absolutelyContinuous {b P : ℝ → ℝ} {K : ℝ≥0}
    (hb : Differentiable ℝ b) (hA : LipschitzWith K (deriv b)) (hP : ContDiff ℝ 2 P)
    (s a c : ℝ) :
    let W := fun x => Real.exp (s * b x) * P x
    AbsolutelyContinuousOnInterval W a c ∧ AbsolutelyContinuousOnInterval (deriv W) a c := by
  dsimp only
  let W := fun x => Real.exp (s * b x) * P x
  have hb₁ : ContDiff ℝ 1 b := contDiff_one_iff_deriv.mpr ⟨hb, hA.continuous⟩
  have hP₁ : ContDiff ℝ 1 P := hP.of_le (by norm_num)
  have hDP : ContDiff ℝ 1 (deriv P) := hP.deriv'
  have hE : ContDiff ℝ 1 (fun x => Real.exp (s * b x)) :=
    Real.contDiff_exp.comp (contDiff_const.mul hb₁)
  have hPdiff := hP₁.differentiable (by norm_num)
  have hw : deriv W = fun x => Real.exp (s * b x) * (deriv P x + s * deriv b x * P x) :=
    funext fun x => (derivative_exp_weight_mul (s := s) (hb x).hasDerivAt
      (hPdiff x).hasDerivAt).deriv
  have hPac := hP₁.contDiffOn.absolutelyContinuousOnInterval (a := a) (b := c)
  have hDPac := hDP.contDiffOn.absolutelyContinuousOnInterval (a := a) (b := c)
  have hAac := hA.lipschitzOnWith.absolutelyContinuousOnInterval (a := a) (b := c)
  have hEac := hE.contDiffOn.absolutelyContinuousOnInterval (a := a) (b := c)
  refine ⟨hEac.fun_mul hPac, ?_⟩
  change AbsolutelyContinuousOnInterval (deriv W) a c
  rw [hw]
  exact hEac.fun_mul (hDPac.add ((hAac.const_mul s).fun_mul hPac))

/-- The spatial part of H1, paired against the actual signed-height multiplier.
The four boundary hypotheses are satisfied by a smooth integral tangent supported strictly
inside the interval. Only the first weight slope is required to be Lipschitz. -/
theorem weak_conjugation_spatial_integral {b P : ℝ → ℝ} {K : ℝ≥0}
    (hb : Differentiable ℝ b) (hA : LipschitzWith K (deriv b)) (hP : ContDiff ℝ 4 P)
    (a c : ℝ) (ha : P a = 0) (hc : P c = 0) (hda : deriv P a = 0) (hdc : deriv P c = 0) :
    let Y := fun x => Real.exp (-b x) * P x
    let A := deriv b
    let Q := fun x => Real.exp (-b x) * Y x
    let P₂ := deriv (deriv P)
    let P₄ := deriv (deriv P₂)
    (∫ x in a..c, (-(P₄ x) - P₂ x) * Q x) =
      ∫ x in a..c, -((deriv (deriv Y) x + A x ^ 2 * Y x) ^ 2) +
        (2 * A x * deriv Y x + deriv A x * Y x) ^ 2 +
        deriv Y x ^ 2 - (A x * Y x) ^ 2 := by
  dsimp only
  let Y := fun x => Real.exp (-b x) * P x
  let Q := fun x => Real.exp (-b x) * Y x
  let P₂ := deriv (deriv P)
  let P₃ := deriv P₂
  let P₄ := deriv P₃
  have hP₁ : ContDiff ℝ 3 (deriv P) := hP.deriv'
  have hP₂ : ContDiff ℝ 2 P₂ := hP₁.deriv'
  have hP₃ : ContDiff ℝ 1 P₃ := hP₂.deriv'
  have hP₁one : ContDiff ℝ 1 (deriv P) := hP₁.of_le (by norm_num)
  have hP₂one : ContDiff ℝ 1 P₂ := hP₂.of_le (by norm_num)
  have hPac := hP₁one.contDiffOn.absolutelyContinuousOnInterval (a := a) (b := c)
  have h₂ac := hP₂one.contDiffOn.absolutelyContinuousOnInterval (a := a) (b := c)
  have h₃ac := hP₃.contDiffOn.absolutelyContinuousOnInterval (a := a) (b := c)
  have hPtwo : ContDiff ℝ 2 P := hP.of_le (by norm_num)
  have hb₁ := contDiff_one_iff_deriv.mpr ⟨hb, hA.continuous⟩
  have Yone : ContDiff ℝ 1 Y :=
    (Real.contDiff_exp.comp hb₁.neg).mul (hP.of_le (by norm_num))
  have hY : Differentiable ℝ Y := Yone.differentiable (by norm_num)
  have hDY : ∀ᵐ x : ℝ, DifferentiableAt ℝ (deriv Y) x := by
    filter_upwards [hA.ae_differentiableAt_real] with x hx
    have hdp : Differentiable ℝ (deriv P) := hP₁.differentiable (by norm_num)
    simpa only [neg_one_mul] using
      (derivative2_exp_weight_mul (-1) x hb (hP.differentiable (by norm_num)) hx (hdp x)).differentiableAt
  have hPQ : Q = fun x => Real.exp ((-2 : ℝ) * b x) * P x := by
    funext x
    dsimp [Q, Y]
    rw [← mul_assoc, ← Real.exp_add, show -b x + -b x = -2 * b x by ring]
  have hQac : AbsolutelyContinuousOnInterval Q a c ∧ AbsolutelyContinuousOnInterval (deriv Q) a c := by
    rw [hPQ]
    exact exp_weight_mul_absolutelyContinuous hb hA hPtwo (-2) a c
  have hQzero (x : ℝ) (h : P x = 0) : Q x = 0 := by simp [hPQ, h]
  have hQdzero (x : ℝ) (h : P x = 0) (hd : deriv P x = 0) : deriv Q x = 0 := by
    rw [hPQ]
    have hdiff := (hP.differentiable (by norm_num) x).hasDerivAt
    rw [(derivative_exp_weight_mul (s := -2) (hb x).hasDerivAt hdiff).deriv, h, hd]
    ring
  have h₂ : (∫ x in a..c, Q x * P₂ x) = -(∫ x in a..c, deriv Q x * deriv P x) := by
    have h' := hQac.1.integral_mul_deriv_eq_deriv_mul hPac
    change (∫ x in a..c, Q x * P₂ x) = _ at h'
    simpa only [hQzero a ha, hQzero c hc, zero_mul, sub_self, zero_sub] using h'
  have h₄ : (∫ x in a..c, Q x * P₄ x) = ∫ x in a..c, deriv (deriv Q) x * P₂ x := by
    have h' := hQac.1.integral_mul_deriv_eq_deriv_mul h₃ac
    have h'' := hQac.2.integral_mul_deriv_eq_deriv_mul h₂ac
    change (∫ x in a..c, Q x * P₄ x) = _ at h'
    change (∫ x in a..c, deriv Q x * P₃ x) = _ at h''
    simp only [hQzero a ha, hQzero c hc, zero_mul, sub_self, zero_sub] at h'
    simp only [hQdzero a ha hda, hQdzero c hc hdc, zero_mul, sub_self, zero_sub] at h''
    rw [h', h'']; ring
  have hpos : (fun x => Real.exp (b x) * Y x) = P := by
    funext x
    dsimp [Y]
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hsp := weak_conjugation_spatial_ae hb hA hY hDY
  dsimp only at hsp
  rw [hpos] at hsp
  change (∫ x in a..c, (-(P₄ x) - P₂ x) * Q x) = _
  calc
    _ = ∫ x in a..c, -(Q x * P₄ x) - Q x * P₂ x := by
      apply intervalIntegral.integral_congr
      intro x _
      ring
    _ = -(∫ x in a..c, deriv (deriv Q) x * P₂ x) + ∫ x in a..c, deriv Q x * deriv P x := by
      have hi₄ : IntervalIntegrable (fun x => Q x * P₄ x) volume a c :=
        h₃ac.intervalIntegrable_deriv.continuousOn_mul hQac.1.continuousOn
      have hi₂ : IntervalIntegrable (fun x => Q x * P₂ x) volume a c :=
        hPac.intervalIntegrable_deriv.continuousOn_mul hQac.1.continuousOn
      have hi₄' : IntervalIntegrable (fun x => -(Q x * P₄ x)) volume a c := hi₄.neg
      have hhsub : (∫ x in a..c, -(Q x * P₄ x) - Q x * P₂ x) =
          (∫ x in a..c, -(Q x * P₄ x)) - ∫ x in a..c, Q x * P₂ x :=
        intervalIntegral.integral_sub hi₄' hi₂
      have hhneg : (∫ x in a..c, -(Q x * P₄ x)) = -(∫ x in a..c, Q x * P₄ x) :=
        intervalIntegral.integral_neg
      rw [hhsub, hhneg, h₄, h₂]
      ring
    _ = ∫ x in a..c, -(P₂ x * deriv (deriv Q) x) + deriv P x * deriv Q x := by
      have haI : IntervalIntegrable (fun x => deriv (deriv Q) x * P₂ x) volume a c :=
        hQac.2.intervalIntegrable_deriv.mul_continuousOn h₂ac.continuousOn
      have haI' : IntervalIntegrable (fun x => -(deriv (deriv Q) x * P₂ x)) volume a c := haI.neg
      have hbI : IntervalIntegrable (fun x => deriv Q x * deriv P x) volume a c :=
        (hQac.2.continuousOn.mul hPac.continuousOn).intervalIntegrable
      have hhneg : (∫ x in a..c, -(deriv (deriv Q) x * P₂ x)) =
          -(∫ x in a..c, deriv (deriv Q) x * P₂ x) := intervalIntegral.integral_neg
      have hsum : (∫ x in a..c, -(deriv (deriv Q) x * P₂ x) + deriv Q x * deriv P x) =
          (∫ x in a..c, -(deriv (deriv Q) x * P₂ x)) + ∫ x in a..c, deriv Q x * deriv P x :=
        intervalIntegral.integral_add haI' hbI
      rw [← hhneg, ← hsum]
      apply intervalIntegral.integral_congr
      intro x _
      ring
    _ = _ := intervalIntegral.integral_congr_ae (hsp.mono fun _ hx _ => hx)

end KS.Stability
