import KS.Stability.Clamped.AdjointCurve
import KS.Stability.Clamped.BackwardSection
open Set MeasureTheory
open scoped NNReal ContDiff Topology
namespace KS.Stability
variable {T : ℝ≥0}

/-- The original pulled generator acting on a test, rather than its adjoint. -/
noncomputable def pulledPrimal (l d v e : ℝ) (U g : ℝ → ℝ) (y : ℝ) : ℝ :=
  -d⁻¹^4 * iteratedDeriv 4 g y - d⁻¹^2 * iteratedDeriv 2 g y +
    ((v+e*y-U (l+d*y))/d) * deriv g y + e/(2*d) * g y

theorem actual_primal_curve (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (hs : 0 < s) (l d : C(TimeInterval T, ℝ)) (hd : ∀ t, 0 < d t)
    (v e : ℝ) (g : ℝ → ℝ) (hg : ContDiff ℝ 4 g) :
    ∃ G : C(TimeInterval T, CellL2), ∀ t,
      (G t : ℝ → ℝ) =ᵐ[cellMeasure]
        pulledPrimal (l t) (d t) v e (physicalKSHeightSlope φ hφ (s+t.val)) g := by
  have hu := (pulledPhysicalSlope φ hφ s hs l d).continuous
  change Continuous (fun p : TimeInterval T × ℝ =>
    physicalKSHeightSlope φ hφ (s+p.1.val) (l p.1+d p.1*p.2)) at hu
  have hi : Continuous (fun p : TimeInterval T × ℝ => (d p.1)⁻¹) :=
    (d.continuous.comp continuous_fst).inv₀ (fun p => (hd p.1).ne')
  have h0 := hg.continuous.comp (continuous_snd (X := TimeInterval T))
  have h1 := (hg.continuous_deriv (by decide)).comp (continuous_snd (X := TimeInterval T))
  have h2 := (hg.continuous_iteratedDeriv 2 (by decide)).comp (continuous_snd (X := TimeInterval T))
  have h4 := (hg.continuous_iteratedDeriv' 4).comp (continuous_snd (X := TimeInterval T))
  let J := fun p : TimeInterval T × ℝ =>
    pulledPrimal (l p.1) (d p.1) v e (physicalKSHeightSlope φ hφ (s+p.1.val)) g p.2
  have hJ : Continuous J := by
    dsimp only [J, pulledPrimal]
    simp only [div_eq_mul_inv, mul_inv_rev]
    exact ((((hi.pow 4).neg.mul h4).sub ((hi.pow 2).mul h2)).add
      ((((continuous_const.add (continuous_const.mul continuous_snd)).sub hu).mul hi).mul h1)).add
        ((continuous_const.mul (hi.mul continuous_const)).mul h0)
  exact cell_curve ⟨J, hJ⟩

/-- The finite transpose places derivatives on the prescribed smooth test.
Only the field's two clamped traces are used at each wall. -/
theorem reverse_test_primal (d : ℝ) (hd : 0 < d) (B : ℝ → ℝ) (hB : Continuous B)
    (z : ℝ) (f g : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 4 g)
    (h₀ : f 0 = 0) (h₁ : f 1 = 0) (hf₀ : deriv f 0 = 0) (hf₁ : deriv f 1 = 0) :
    (∫ y in (0:ℝ)..1, -d⁻¹^4 * iteratedDeriv 2 g y * iteratedDeriv 2 f y +
      d⁻¹^2 * deriv g y * deriv f y + (B y * deriv g y + z * g y) * f y) =
      ∫ y in (0:ℝ)..1, f y * (-d⁻¹^4 * iteratedDeriv 4 g y -
        d⁻¹^2 * iteratedDeriv 2 g y + B y * deriv g y + z * g y) := by
  let A := fun y => -d⁻¹^4 * iteratedDeriv 2 f y * iteratedDeriv 2 g y +
    d⁻¹^2 * deriv f y * deriv g y
  let C := fun y => f y * (-d⁻¹^4 * iteratedDeriv 4 g y - d⁻¹^2 * iteratedDeriv 2 g y)
  let D := fun y => (B y * deriv g y + z * g y) * f y
  have H : (∫ y in (0:ℝ)..1, A y) = ∫ y in (0:ℝ)..1, C y := by
    simpa [A, C] using
      clamped_test_adjoint 0 d 0 0 hd (fun _ => 0) f g contDiff_const hf hg h₀ h₁ hf₀ hf₁
  have hf0 := hf.continuous
  have hf1 := hf.continuous_deriv (by decide)
  have hf2 := hf.continuous_iteratedDeriv' 2
  have hg0 := hg.continuous
  have hg1 := hg.continuous_deriv (by decide)
  have hg2 := hg.continuous_iteratedDeriv 2 (by decide)
  have hg4 := hg.continuous_iteratedDeriv' 4
  have hA : Continuous A := by dsimp [A]; fun_prop
  have hC : Continuous C := by dsimp [C]; fun_prop
  have hD : Continuous D := by dsimp [D]; fun_prop
  calc
    _ = ∫ y in (0:ℝ)..1, A y + D y :=
      intervalIntegral.integral_congr (fun _ _ => by dsimp [A, D]; ring)
    _ = (∫ y in (0:ℝ)..1, A y) + ∫ y in (0:ℝ)..1, D y :=
      intervalIntegral.integral_add (hA.intervalIntegrable ..) (hD.intervalIntegrable ..)
    _ = (∫ y in (0:ℝ)..1, C y) + ∫ y in (0:ℝ)..1, D y := by rw [H]
    _ = ∫ y in (0:ℝ)..1, C y + D y :=
      (intervalIntegral.integral_add (hC.intervalIntegrable ..) (hD.intervalIntegrable ..)).symm
    _ = _ := intervalIntegral.integral_congr (fun _ _ => by dsimp [C, D]; ring)

end KS.Stability
