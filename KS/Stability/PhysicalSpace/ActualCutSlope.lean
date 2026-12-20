import KS.Stability.Estimates.ConservativeRectangle
import KS.Stability.Estimates.ConservativeCutFlux
import KS.Stability.PhysicalSpace.SlopeFluxError

open Set MeasureTheory SchwartzMap
open scoped NNReal Convolution
namespace KS.Stability

theorem smooth_real_convolution (n : ℕ) (g : ℝ → ℂ) (hg : LocallyIntegrable g volume)
    (ρ : Schwartz) (hc : HasCompactSupport (ρ : ℝ → ℂ)) :
    ContDiff ℝ n (conservative_convolution g ρ) :=
  Complex.reCLM.contDiff.comp (hc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ) hg (ρ.smooth n))

/-- The conservative spatial bound on an actual time slice. Its nonlocal
residual has the same physical representative used by the spacetime bound. -/
theorem actual_cut_slope (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) (t : TimeInterval T) (z : L2) (ρ : Schwartz)
    (hc : HasCompactSupport (ρ : ℝ → ℂ)) (hr : ∀ y, (ρ y).im = 0)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 4 χ) (m o k : ℝ) (hm : |m|=1) (hk : 1 ≤ k)
    {a b : ℝ} (hab : a ≤ b) (ha : χ a = 0) (hb : χ b = 0)
    (hda : deriv χ a = 0) (hdb : deriv χ b = 0) :
    let U := physicalKSHeightSlope φ hφ ((s : ℝ)+t.val)
    let w := daviesWeight m o
    let V := conservative_convolution z ρ
    let F := conservative_convolution (fun y => (U y : ℂ)*z y) ρ
    let Y := χ*V
    let J := fun x => deriv w x*Y x+w x*deriv Y x
    let G := fun x => -iteratedDeriv 4 V x-iteratedDeriv 2 V x-deriv F x
    let C := centeredLinearizedHeightDriftError ρ U (fun y => (z y).re)
    (∀ x ∈ Icc a b, |U x| ≤ k^3) →
    (∫ x in a..b, w x*Y x*(χ x*G x)) + (∫ x in a..b, w x*(iteratedDeriv 2 Y x)^2)/4 ≤
      29*k^4*(∫ x in a..b,w x*(Y x)^2) + ∫ x in a..b,
        w x*Y x*linearizedHeightCutoffSource χ V 0 x + χ x*(-C x)*J x + w x*Y x*deriv χ x*F x := by
  intro U w V F Y J G C hcap
  have hp : 0 < s+timeNNReal t := lt_of_lt_of_le hs (le_add_of_nonneg_right zero_le)
  let u := shiftedKSHeightSlope φ hφ s T t
  let g := productL1 u z + productL1 z u
  have he : (g : ℝ → ℂ) =ᵐ[volume] (fun y => (U y : ℂ)*z y) :=
    linearizedHeight_physical_source_ae φ hφ s T t hp z
  have hfl : LocallyIntegrable (fun y => (U y : ℂ)*z y) volume :=
    (locallyIntegrable_congr he).mp ((Lp.memLp g).locallyIntegrable (le_refl _))
  have hV : ContDiff ℝ 4 V := smooth_real_convolution 4 z ((Lp.memLp z).locallyIntegrable (by norm_num)) ρ hc
  have hF : ContDiff ℝ 1 F := smooth_real_convolution 1 _ hfl ρ hc
  have hU : Continuous U := (physicalKSHeightSlope_lipschitz φ hφ (add_pos_of_pos_of_nonneg (show (0:ℝ)<s from hs) t.property.1)).choose_spec.continuous
  have H := conservative_cut_flux χ V F U hχ hV hF hU m o k hm hk hab ha hb hda hdb hcap
  have eq (x : ℝ) : F x-U x*V x = -C x := slope_flux_error φ hφ s T hs t z ρ hr x
  dsimp only at H
  simp_rw [eq] at H
  exact H

end KS.Stability
