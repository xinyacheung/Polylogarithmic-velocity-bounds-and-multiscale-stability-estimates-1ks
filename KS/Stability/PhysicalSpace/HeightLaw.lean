import KS.Regularity.HeightClassical
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace KS.Stability

/-- The physical height is twice the real part of the W34 height representative. -/
noncomputable def physicalKSHeight (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (t x : ℝ) : ℝ :=
  2 * (globalHeightRepresentativeTime φ₀ hφ t x).re

/-- The physical velocity is the spatial slope of the physical height. -/
noncomputable def physicalKSHeightSlope (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (t x : ℝ) : ℝ :=
  2 * (iteratedDeriv 1 (fun y => globalHeightRepresentativeTime φ₀ hφ t y) x).re

/-- The physical linear term in the height equation. -/
noncomputable def physicalKSHeightLinearTerm (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (t x : ℝ) : ℝ :=
  -2 * (iteratedDeriv 2 (fun y => globalHeightRepresentativeTime φ₀ hφ t y) x +
    iteratedDeriv 4 (fun y => globalHeightRepresentativeTime φ₀ hφ t y) x).re

theorem hasDerivAt_twiceRe {f : ℝ → ℂ} {d : ℂ} {s : ℝ}
    (hd : HasDerivAt f d s) : HasDerivAt (fun y => 2 * (f y).re) (2 * d.re) s := by
  exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hd).const_mul 2)

theorem physicalKSHeight_derivative_laws (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y => physicalKSHeight φ₀ hφ t y) (physicalKSHeightSlope φ₀ hφ t x) x ∧
    HasDerivAt (fun s => physicalKSHeight φ₀ hφ s x)
      (physicalKSHeightLinearTerm φ₀ hφ t x - (physicalKSHeightSlope φ₀ hφ t x) ^ 2 / 2) t := by
  let F := fun t y : ℝ => globalHeightRepresentativeTime φ₀ hφ t y
  have hp := globalHeightRepresentativeTime_classical_properties φ₀ hφ
  dsimp only at hp
  have hd : HasDerivAt (F t) (iteratedDeriv 1 (F t) x) x := by
    rw [iteratedDeriv_one]
    exact ((hp.2.1 t ht).differentiable (by norm_num) x).hasDerivAt
  have hstar : ∀ y, star (F t y) = F t y := hp.2.2.2.2.2.2.2.1 t
  have him : ∀ y, (F t y).im = 0 := by
    intro y
    have hy := congrArg Complex.im (hstar y)
    change -(F t y).im = (F t y).im at hy
    linarith only [hy]
  have himd : (iteratedDeriv 1 (F t) x).im = 0 := by
    have hdi : HasDerivAt (fun y => (F t y).im) (iteratedDeriv 1 (F t) x).im x :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd
    have h0 : HasDerivAt (fun y => (F t y).im) 0 x :=
      (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall him)
    exact hdi.unique h0
  have hdt := (hp.2.2.2.2.2.2.2.2 t ht x).1
  have hreal := hasDerivAt_twiceRe hdt
  have hcoef :
      2 * (-(iteratedDeriv 1 (F t) x)^2 - iteratedDeriv 2 (F t) x -
        iteratedDeriv 4 (F t) x).re =
      physicalKSHeightLinearTerm φ₀ hφ t x - (physicalKSHeightSlope φ₀ hφ t x) ^ 2 / 2 := by
    unfold physicalKSHeightLinearTerm physicalKSHeightSlope
    rw [Complex.sub_re, Complex.sub_re, Complex.neg_re, pow_two, Complex.mul_re, himd,
      Complex.add_re]
    ring
  exact ⟨hasDerivAt_twiceRe hd, hreal.congr_deriv hcoef⟩

end KS.Stability
