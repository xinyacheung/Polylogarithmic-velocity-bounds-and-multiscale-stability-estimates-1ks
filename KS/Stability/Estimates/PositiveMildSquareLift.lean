import KS.Stability.Estimates.PositiveMildDerivativeLift

open MeasureTheory SchwartzMap LineDeriv
open scoped NNReal ContDiff

namespace KS.Stability

/-- The actual second derivative of the quadratic forcing in the
positive-time restart has a continuous H² lift. -/
theorem exists_mildSquareSecondH2Trajectory (η : ℝ) (δ T : ℝ≥0)
    (hδ : 0 < δ) (hδT : δ ≤ T) (f : L2) (u : Trajectory T)
    (hu : IsWeightedMildSolution η T f u) :
    let U := mildH2TrajectoryFrom η δ T hδ f u
    ∃ G : C(Set.Icc (δ : ℝ) (T : ℝ), H2),
      ∀ t, h2ToL2 (G t) = h2TailSquareData h2D2 U t := by
  dsimp only
  let U := mildH2TrajectoryFrom η δ T hδ f u
  let V := mildD2H2Trajectory η δ T hδ hδT f u
  obtain ⟨W,hW⟩ := exists_mildD1H2Trajectory η δ T hδ hδT f u hu
  let G : Set.Icc (δ : ℝ) (T : ℝ) → H2 :=
    fun t => (2 : ℂ) • h2Mul (U t) (V t) + (2 : ℂ) • h2Mul (W t) (W t)
  have hc : Continuous G :=
    (((h2Mul.continuous.comp U.continuous).clm_apply V.continuous).const_smul (2 : ℂ)).add
      ((continuous_h2Square.comp W.continuous).const_smul (2 : ℂ))
  refine ⟨⟨G,hc⟩,fun t => ?_⟩
  have hV : h2ToL2 (V t) = h2D2 (U t) :=
    h2ToL2_mildD2H2Trajectory η δ T hδ hδT f u hu t
  change h2ToL2 (G t) = h2D2 (h2Mul (U t) (U t))
  rw [show G t = (2 : ℂ) • h2Mul (U t) (V t) + (2 : ℂ) • h2Mul (W t) (W t) from rfl,
    map_add,map_smul,map_smul,h2D2_h2Mul]
  apply Lp.ext
  filter_upwards [
    Lp.coeFn_add ((2 : ℂ) • h2ToL2 (h2Mul (U t) (V t))) ((2 : ℂ) • h2ToL2 (h2Mul (W t) (W t))),
    Lp.coeFn_smul (2 : ℂ) (h2ToL2 (h2Mul (U t) (V t))),
    Lp.coeFn_smul (2 : ℂ) (h2ToL2 (h2Mul (W t) (W t))),
    coeFn_h2ToL2_h2Mul (U t) (V t),coeFn_h2ToL2_h2Mul (W t) (W t),coeFn_h2Product2 (U t) (U t)]
    with x hAdd hMulUV hMulW hUV hWW h2
  simp only [hAdd,Pi.add_apply,hMulUV,hMulW,Pi.smul_apply,smul_eq_mul,hUV,hWW,h2,hV,(hW t).1]
  ring


end KS.Stability
