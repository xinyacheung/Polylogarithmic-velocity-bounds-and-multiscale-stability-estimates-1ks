import KS.Foundations.RepresentativeSpatialDerivative

open MeasureTheory
open scoped NNReal ContDiff

namespace KS.Stability

/-- Identify the real jet with the first two classical spatial
derivatives of the physical primitive whenever its genuine weak
slope lies in H². -/
theorem real_primitive_spatial_jet_of_actual_slope
    (P : H1) (Z : H2) (hZ : h2ToL2 Z = h1D1 P) :
    let V := fun x => (h1Representative P x).re
    ContDiff ℝ 2 V ∧ deriv V = (fun x => (h2Representative0 Z x).re) ∧
      deriv (deriv V) = (fun x => (h2Representative1 Z x).re) := by
  dsimp only
  let V := fun x => (h1Representative P x).re
  let Z₀ := fun x => (h2Representative0 Z x).re
  let Z₁ := fun x => (h2Representative1 Z x).re
  have h₀ (x : ℝ) : HasDerivAt V (Z₀ x) x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_h1Representative_of_h2ToL2_eq_h1D1 P Z hZ x)
  have h₁ (x : ℝ) : HasDerivAt Z₀ (Z₁ x) x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_h2Representative0 Z x)
  have e₀ : deriv V = Z₀ := funext fun x => (h₀ x).deriv
  have e₁ : deriv Z₀ = Z₁ := funext fun x => (h₁ x).deriv
  change ContDiff ℝ 2 V ∧ deriv V = Z₀ ∧ deriv (deriv V) = Z₁
  refine ⟨?_,e₀,by rw [e₀,e₁]⟩
  have hZ₀ : ContDiff ℝ 1 Z₀ := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun x => (h₁ x).differentiableAt,?_⟩
    rw [e₁]
    exact Complex.continuous_re.comp (h2Representative1 Z).continuous
  rw [show (2 : ℕ∞ω) = 1+1 by decide, contDiff_succ_iff_deriv]
  refine ⟨fun x => (h₀ x).differentiableAt, ?_, ?_⟩
  · intro hn
    exact False.elim ((by decide : (1 : ℕ∞ω) ≠ ω) hn)
  · rw [e₀]
    exact hZ₀


end KS.Stability
