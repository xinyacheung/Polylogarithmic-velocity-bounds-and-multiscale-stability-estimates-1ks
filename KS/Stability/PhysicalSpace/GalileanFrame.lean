import KS.Stability.Estimates.AffineSpatialPathDerivative
import KS.Stability.PhysicalSpace.NaturalCutoffDivergence
import KS.Stability.PhysicalSpace.DeepPastPDE

open Filter Set
open scoped ContDiff

namespace KS.Stability

/-- The same real physical background observed from one fixed
Galilean frame, with no modification outside the protected region. -/
noncomputable def physicalKSGalileanVelocity (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (p s t x : ℝ) : ℝ :=
  physicalKSHeightSlope φ hφ t (x+p*(t-s))-p

/-- The height gauge that gives the correct HJ time derivative in
the same Galilean frame. -/
noncomputable def physicalKSGalileanHeight (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (p s t x : ℝ) : ℝ :=
  physicalKSHeight φ hφ t (x+p*(t-s))-p*x-p^2*(t-s)/2

private theorem physicalKS_slope_jet_joint (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (n : ℕ) (hn : n ≤ 3) :
    ContinuousOn (fun z : ℝ × ℝ => iteratedDeriv n
      (physicalKSHeightSlope φ hφ z.1) z.2)
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
  have H := continuousOn_iteratedDeriv_globalHeightRepresentativeTime_joint φ hφ (n+1)
    (by omega)
  have hc : ContinuousOn (fun z : ℝ × ℝ =>
      2*(iteratedDeriv (n+1) (fun x => globalHeightRepresentativeTime φ hφ z.1 x) z.2).re)
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    continuousOn_const.mul (Complex.continuous_re.comp_continuousOn H)
  refine hc.congr ?_
  intro z hz
  exact congrFun (physicalKSHeightSlope_iteratedDeriv φ hφ hz.1 n (by omega)) z.2

private theorem physicalKS_galilean_spatial_jet (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (p s t x : ℝ) (n : ℕ) (hn : 0 < n) :
    iteratedDeriv n (physicalKSGalileanVelocity φ hφ p s t) x =
      iteratedDeriv n (physicalKSHeightSlope φ hφ t) (x+p*(t-s)) := by
  unfold physicalKSGalileanVelocity
  have e : (fun y => physicalKSHeightSlope φ hφ t (y+p*(t-s))-p) =
      fun y => -p+physicalKSHeightSlope φ hφ t (y+p*(t-s)) := by
    funext y
    ring
  change iteratedDeriv n (fun y => physicalKSHeightSlope φ hφ t (y+p*(t-s))-p) x = _
  rw [e,iteratedDeriv_const_add hn,iteratedDeriv_comp_add_const]

/-- The actual Galilean slope satisfies the original equation in
the new coordinates. In particular the cutoff equation may be
derived inside that frame using its smaller velocity cap. -/
theorem hasDerivAt_physicalKSGalileanVelocity_PDE (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (p s : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    let v := physicalKSGalileanVelocity φ hφ p s t
    HasDerivAt (fun τ => physicalKSGalileanVelocity φ hφ p s τ x)
      (-(iteratedDeriv 4 v x)-iteratedDeriv 2 v x-v x*deriv v x) t := by
  dsimp only
  let U := physicalKSHeightSlope φ hφ
  let q := fun t x => deriv (U t) x
  let y := x+p*(t-s)
  have hq : ContinuousOn (Function.uncurry q) (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
    change ContinuousOn (fun z : ℝ × ℝ => deriv (U z.1) z.2) _
    simpa only [U,iteratedDeriv_one] using physicalKS_slope_jet_joint φ hφ 1 (by decide)
  have hDx (r : ℝ) (hr : 0 < r) (z : ℝ) : HasDerivAt (U r) (q r z) z :=
    ((physicalKSHeightSlope_space_contDiff_four φ hφ hr).differentiable (by norm_num) z).hasDerivAt
  have H := hasDerivAt_on_affine_spatial_path ht
    (hasDerivAt_physicalKSHeightSlope_PDE φ hφ ht y) hDx hq (p := p)
  have he : (fun τ => U τ (y+p*(τ-t))-p) = fun τ => physicalKSGalileanVelocity φ hφ p s τ x := by
    funext τ
    unfold physicalKSGalileanVelocity
    change U τ (y+p*(τ-t))-p = U τ (x+p*(τ-s))-p
    rw [show y+p*(τ-t) = x+p*(τ-s) by dsimp [y]; ring]
  have H' := H.sub_const p
  rw [he] at H'
  apply H'.congr_deriv
  rw [←iteratedDeriv_one (f := physicalKSGalileanVelocity φ hφ p s t),
    physicalKS_galilean_spatial_jet φ hφ p s t x 4 (by decide),
    physicalKS_galilean_spatial_jet φ hφ p s t x 2 (by decide),
    physicalKS_galilean_spatial_jet φ hφ p s t x 1 (by decide),iteratedDeriv_one]
  change -(iteratedDeriv 4 (U t) y)-iteratedDeriv 2 (U t) y-U t y*deriv (U t) y +
    p*deriv (U t) y = -(iteratedDeriv 4 (U t) y)-iteratedDeriv 2 (U t) y-(U t y-p)*deriv (U t) y
  ring

/-- The physical material identity on the same moving height, with no
extraneous background acceleration. -/
theorem hasDerivAt_physicalKSGalileanHeight_time (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (p s : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun τ => physicalKSGalileanHeight φ hφ p s τ x)
      (physicalKSHeightLinearTerm φ hφ t (x+p*(t-s))-
        (physicalKSGalileanVelocity φ hφ p s t x)^2/2) t := by
  let U := physicalKSHeightSlope φ hφ
  let H := physicalKSHeight φ hφ
  let y := x+p*(t-s)
  have Hc : ContinuousOn (Function.uncurry U) (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
    change ContinuousOn (fun z : ℝ × ℝ => U z.1 z.2) _
    simpa only [U,iteratedDeriv_zero] using physicalKS_slope_jet_joint φ hφ 0 (by decide)
  have Hx (r : ℝ) (hr : 0 < r) (z : ℝ) : HasDerivAt (H r) (U r z) z :=
    (physicalKSHeight_derivative_laws φ hφ hr z).1
  have D := hasDerivAt_on_affine_spatial_path ht
    (physicalKSHeight_derivative_laws φ hφ ht y).2 Hx Hc (p := p)
  have E := ((hasDerivAt_id t).sub_const s).const_mul (p^2/2)
  have D' := (D.sub_const (p*x)).fun_sub E
  have he : (fun τ => H τ (y+p*(τ-t))-p*x-(p^2/2)*(τ-s)) =
      fun τ => physicalKSGalileanHeight φ hφ p s τ x := by
    funext τ
    unfold physicalKSGalileanHeight
    change H τ (y+p*(τ-t))-p*x-(p^2/2)*(τ-s) = H τ (x+p*(τ-s))-p*x-p^2*(τ-s)/2
    rw [show y+p*(τ-t) = x+p*(τ-s) by dsimp [y]; ring]
    ring
  change HasDerivAt (fun τ => H τ (y+p*(τ-t))-p*x-(p^2/2)*(τ-s)) _ t at D'
  rw [he] at D'
  apply D'.congr_deriv
  change physicalKSHeightLinearTerm φ hφ t y-(U t y)^2/2+p*U t y-(p^2/2)*1 =
    physicalKSHeightLinearTerm φ hφ t y-(U t y-p)^2/2
  ring


end KS.Stability
