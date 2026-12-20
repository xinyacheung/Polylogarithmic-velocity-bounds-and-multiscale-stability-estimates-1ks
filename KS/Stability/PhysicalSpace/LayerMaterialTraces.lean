import KS.Stability.PhysicalSpace.LinearizedHeightEnergyMaterialTrace
import KS.Stability.PhysicalSpace.LayerSpatialConjugation
import KS.Stability.FiniteIntervals.LayerWeight

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology BigOperators

namespace KS.Stability

private theorem finite_real_local_lipschitz_sum {κ : Type*} [Fintype κ]
    (K : κ → ℝ≥0) (f : κ → ℝ → ℝ) (I : Set ℝ)
    (h : ∀ j, LipschitzOnWith (K j) (f j) I) :
    LipschitzOnWith (∑ j, K j) (fun x => ∑ j, f j x) I := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [dist_eq_norm, ← Finset.sum_sub_distrib, NNReal.coe_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← dist_eq_norm]
  exact (h j).dist_le_mul x hx y hy

private theorem exp_neg_lipschitzOn_absolutelyContinuous
    {a c : ℝ} (B : ℝ → ℝ) {K : ℝ≥0}
    (hB : LipschitzOnWith K B (uIcc a c)) :
    AbsolutelyContinuousOnInterval (fun t => Real.exp (-B t)) a c := by
  obtain ⟨C,hC⟩ := isCompact_uIcc.bddAbove_image hB.continuousOn.norm
    (f := fun t => ‖B t‖) (K := uIcc a c)
  let L : ℝ≥0 := ⟨Real.exp (max 0 C), by positivity⟩
  have hmap : MapsTo B (uIcc a c) (Icc (-max 0 C) (max 0 C)) := by
    intro x hx
    apply abs_le.mp
    simpa only [Real.norm_eq_abs] using (hC (mem_image_of_mem _ hx)).trans (le_max_right 0 C)
  have he : LipschitzOnWith L (fun x : ℝ => Real.exp (-x)) (Icc (-max 0 C) (max 0 C)) := by
    have hD (x : ℝ) : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
      have hd : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id x).neg
      simpa only [mul_neg,mul_one] using hd.exp
    apply (convex_Icc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun x _ => (hD x).hasDerivWithinAt)
    intro x hx
    have hnorm : ‖-Real.exp (-x)‖ ≤ (L : ℝ) := by
      rw [norm_neg, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr (by linarith [hx.1])
    exact_mod_cast hnorm
  exact he.comp_absolutelyContinuousOnInterval hmap hB.absolutelyContinuousOnInterval

set_option maxHeartbeats 1500000 in
/-- The two-time trace identity for the same regularized primitive
tested against the one exponential of all physical height layers. -/
theorem physicalKSLayerWeight_regularized_material_time_traces {k : ℕ}
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T,H1)) (κ : ℝ → Schwartz)
    (h θ : Fin k → ℝ) (hh : ∀ j, 0 < h j) {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) :
    let B := fun t x => ∑ j, physicalKSHeightWeight φ hφ (h j) (θ j) t x
    let V := linearizedHeightRegularizedValue φ hφ s T P₀ P κ
    let U := physicalKSHeightSlope φ hφ
    let M := fun t x => ∑ j, (θ j/2)*(physicalKSHeightLinearTerm φ hφ t x -
      physicalKSFootError φ hφ (h j) hac (t,x) + physicalKSFootGeometry φ hφ (h j) hac (t,x) +
      (deriv (physicalKSHeightGap φ hφ (h j) t) x)^2/2)
    ∀ᵐ x ∂volume,
      let Y := fun t => Real.exp (-B t x)*V t x
      let F := fun t => Real.exp (-B t x)*Y t*
        (linearizedHeightWeakRHS φ hφ s T P (κ x) (t-s)).re +
          (U t x*deriv (B t) x-M t x)*(Y t)^2
      IntervalIntegrable F volume a c ∧
        (∫ t in a..c, F t) = (Y c)^2/2-(Y a)^2/2 := by
  dsimp only
  let B := fun t x => ∑ j, physicalKSHeightWeight φ hφ (h j) (θ j) t x
  let V := linearizedHeightRegularizedValue φ hφ s T P₀ P κ
  let U := physicalKSHeightSlope φ hφ
  let M := fun t x => ∑ j, (θ j/2)*(physicalKSHeightLinearTerm φ hφ t x -
    physicalKSFootError φ hφ (h j) hac (t,x) + physicalKSFootGeometry φ hφ (h j) hac (t,x) +
    (deriv (physicalKSHeightGap φ hφ (h j) t) x)^2/2)
  have hmat := layer_weight_material φ hφ h θ hh ha hac
  have hswap := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae hmat
  filter_upwards [Measure.ae_ae_of_ae_prod hswap] with x hx
  let Y := fun t => Real.exp (-B t x)*V t x
  let E := fun t => (Y t)^2/2
  let F := fun t => Real.exp (-B t x)*Y t*
    (linearizedHeightWeakRHS φ hφ s T P (κ x) (t-s)).re +
      (U t x*deriv (B t) x-M t x)*(Y t)^2
  change IntervalIntegrable F volume a c ∧ (∫ t in a..c, F t) = E c-E a
  choose L hL using (fun j : Fin k =>
    physicalKSHeightGap_uniform_time_lipschitz φ hφ (hh j) ha hac)
  have hB (j : Fin k) : LipschitzOnWith (⟨|θ j/2|,abs_nonneg _⟩ * L j)
      (fun t => physicalKSHeightWeight φ hφ (h j) (θ j) t x) (uIcc a c) := by
    rw [uIcc_of_le hac]
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    have hdist := (hL j x).dist_le_mul u hu v hv
    rw [Real.dist_eq] at hdist ⊢
    change |(θ j/2)*physicalKSHeightGap φ hφ (h j) u x -
      (θ j/2)*physicalKSHeightGap φ hφ (h j) v x| ≤ _
    rw [← mul_sub, abs_mul]
    refine (mul_le_mul_of_nonneg_left hdist (abs_nonneg _)).trans_eq ?_
    change |θ j/2| * ((L j : ℝ) * dist u v) = (|θ j/2| * (L j : ℝ)) * dist u v
    exact (mul_assoc _ _ _).symm
  have hBL := finite_real_local_lipschitz_sum _ _ _ hB
  have hExp := exp_neg_lipschitzOn_absolutelyContinuous (fun t => B t x) hBL
  let R := fun t => (linearizedHeightWeakRHS φ hφ s T P (κ x) (t-s)).re
  have hr : Continuous R :=
    Complex.continuous_re.comp ((continuous_linearizedHeightWeakRHS φ hφ s T P (κ x)).comp
      (continuous_id.sub continuous_const))
  have hdV (t : ℝ) : HasDerivAt (fun u => V u x) (R t) t :=
    hasDerivAt_linearizedHeightRegularizedValue φ hφ s T P₀ P κ t x
  have hV : ContDiff ℝ 1 (fun t => V t x) := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun t => (hdV t).differentiableAt,?_⟩
    rw [funext fun t => (hdV t).deriv]
    exact hr
  have hY := hExp.fun_mul (hV.contDiffOn.absolutelyContinuousOnInterval (a := a) (b := c))
  have hE : AbsolutelyContinuousOnInterval E a c := by
    simpa only [E,pow_two,div_eq_mul_inv] using
      (hY.fun_mul hY).fun_mul
        (LipschitzWith.const (α := ℝ) ((2 : ℝ)⁻¹)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hdiff := hBL.ae_differentiableWithinAt_of_mem_real
  have hce : ∀ᵐ t : ℝ, t ≠ c := by
    apply ae_iff.mpr
    simpa only [not_not, ofPred_eq_eq_singleton] using measure_singleton (μ := (volume : Measure ℝ)) c
  have heq : ∀ᵐ t : ℝ, t ∈ uIoc a c → deriv E t = F t := by
    filter_upwards [hx,hce,hdiff] with t ht htne hb htI
    rw [uIoc_of_le hac] at htI
    have hti : t ∈ Ioo a c := ⟨htI.1,lt_of_le_of_ne htI.2 htne⟩
    have htN : uIcc a c ∈ 𝓝 t := by
      rw [uIcc_of_le hac]
      exact Icc_mem_nhds hti.1 hti.2
    have hb' := (hb (mem_of_mem_nhds htN)).differentiableAt htN
    have hm := ht hti
    change deriv (fun u => B u x) t+U t x*deriv (B t) x = M t x at hm
    have bD := hb'.hasDerivAt
    have hD := (((bD.neg.exp.mul (hdV t)).pow 2).div_const 2).deriv
    change deriv E t = 2*(Real.exp (-B t x)*V t x)^1 *
      (Real.exp (-B t x)*(-deriv (fun u => B u x) t)*V t x+Real.exp (-B t x)*R t)/2 at hD
    rw [hD]
    dsimp only [F,Y,R]
    linear_combination -(Real.exp (-B t x)*V t x)^2 * hm
  refine ⟨hE.intervalIntegrable_deriv.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 heq),?_⟩
  exact (intervalIntegral.integral_congr_ae heq).symm.trans hE.integral_deriv_eq_sub


end KS.Stability