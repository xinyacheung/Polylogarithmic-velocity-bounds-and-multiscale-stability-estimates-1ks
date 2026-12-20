import KS.Stability.PhysicalSpace.SlopeClassicalTime

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

/-- All velocity jets used in the fourth-order reference weight are
the real derivatives of the same original height. -/
theorem physicalKSHeightSlope_iteratedDeriv (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) {t : ℝ} (ht : 0 < t)
    (n : ℕ) (hn : n ≤ 4) :
    iteratedDeriv n (physicalKSHeightSlope φ hφ t) =
      fun x => 2*(iteratedDeriv (n+1) (fun y => globalHeightRepresentativeTime φ hφ t y) x).re := by
  let F := fun y => globalHeightRepresentativeTime φ hφ t y
  have C := (globalHeightRepresentativeTime_spatial_and_timePDE φ hφ t ht).1
  have H (j : ℕ) (hj : j ≤ 4) (x : ℝ) :
      HasDerivAt (iteratedDeriv j F) (iteratedDeriv (j+1) F x) x := by
    have d : Differentiable ℝ (iteratedDeriv j F) := by
      rcases lt_or_eq_of_le hj with hj'|rfl
      · exact (contDiff_iff_iteratedDeriv (n := (4 : ℕ∞))).mp C |>.2 j (by exact_mod_cast hj')
      · exact (continuousOn_globalHeight_fifthSpatialDerivative φ hφ).2 t ht
    simpa only [iteratedDeriv_succ] using (d x).hasDerivAt
  induction n with
  | zero =>
    rw [iteratedDeriv_zero]
    rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih (n.le_succ.trans hn)]
    funext x
    exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (H (n+1) hn x)).const_mul 2).deriv

/-- The physical (twice-height) normalization yields the original
scalar KS slope equation at each strictly positive time. -/
theorem hasDerivAt_physicalKSHeightSlope_PDE (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    let U := physicalKSHeightSlope φ hφ
    HasDerivAt (fun τ => U τ x)
      (-(iteratedDeriv 4 (U t) x)-iteratedDeriv 2 (U t) x-U t x*deriv (U t) x) t := by
  dsimp only
  let F := fun y => globalHeightRepresentativeTime φ hφ t y
  have H := hasDerivAt_physicalKSHeightSlope_time φ hφ ht x
  have hj (n : ℕ) (hn : n ≤ 4) :
      iteratedDeriv n (physicalKSHeightSlope φ hφ t) x =
        2*(iteratedDeriv (n+1) F x).re :=
    congrFun (physicalKSHeightSlope_iteratedDeriv φ hφ ht n hn) x
  have him (y : ℝ) : (F y).im = 0 := by
    have h := congrArg Complex.im (globalHeightRepresentativeTime_star_fixed φ hφ t y)
    change -(F y).im = (F y).im at h
    linarith
  have hD : HasDerivAt F (iteratedDeriv 1 F x) x := by
    rw [iteratedDeriv_one]
    exact (((globalHeightRepresentativeTime_spatial_and_timePDE φ hφ t ht).1.differentiable
      (by norm_num)) x).hasDerivAt
  have hi : (iteratedDeriv 1 F x).im = 0 :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hD).unique
      ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall him))
  have hiD : (deriv F x).im = 0 := by simpa only [iteratedDeriv_one] using hi
  have h1 : deriv (physicalKSHeightSlope φ hφ t) x = 2*(iteratedDeriv 2 F x).re :=
    by simpa only [iteratedDeriv_one] using hj 1 (by norm_num)
  exact H.congr_deriv (by
    change 2*(-2*iteratedDeriv 1 F x*iteratedDeriv 2 F x-iteratedDeriv 3 F x-iteratedDeriv 5 F x).re = _
    rw [hj 4 (by norm_num),hj 2 (by norm_num),h1]
    change _ = -(2*(iteratedDeriv 5 F x).re)-2*(iteratedDeriv 3 F x).re-
      (2*(iteratedDeriv 1 F x).re)*(2*(iteratedDeriv 2 F x).re)
    norm_num [Complex.sub_re,Complex.mul_re,Complex.mul_im,Complex.neg_re,hiD]
    ring)


end KS.Stability
