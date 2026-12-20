import KS.Stability.PhysicalSpace.LinearizedHeightRegularizedWindowL2

open Set MeasureTheory SchwartzMap
open scoped NNReal BigOperators
namespace KS.Stability

theorem davies_cut_jet_continuous (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (p : H1) (P : C(TimeInterval T,H1))
    (hP : IsPhysicalLinearizedHeight φ hφ s T p P) (ρ : Schwartz) (hc : HasCompactSupport (ρ : ℝ → ℂ))
    (χ : ℝ → ℝ) (hw : ContDiff ℝ 4 χ) (n : ℕ) (hn : n ≤ 4) :
    let τ := fun t : ℝ => (s : ℝ)+(Set.projIcc 0 (T : ℝ) T.property (t-s) : ℝ)
    let V := linearizedHeightRegularizedValue φ hφ s T p P (centeredLinearizedHeightKernel ρ)
    Continuous (fun z : ℝ × ℝ => iteratedDeriv n (fun x => χ x*V (τ z.1) x) z.2) := by
  intro τ V
  have H (z : ℝ × ℝ) : iteratedDeriv n (fun x => χ x*V (τ z.1) x) z.2 =
      ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*iteratedDeriv i χ z.2*iteratedDeriv (n-i) (V (τ z.1)) z.2 := by
    have H₄ := hP.regularizedValue_contDiff_four φ hφ s T p P ρ hc (Set.projIcc 0 (T : ℝ) T.property (z.1-s))
    have h : (n : WithTop ℕ∞) ≤ 4 := by exact_mod_cast hn
    exact iteratedDeriv_fun_mul (hw.of_le h).contDiffAt (H₄.of_le h).contDiffAt
  simp_rw [H]
  apply continuous_finsetSum
  intro i hi
  have hi' : i ≤ 4 := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hn
  exact (continuous_const.mul ((hw.continuous_iteratedDeriv i (by exact_mod_cast hi')).comp continuous_snd)).mul
    (hP.regularized_jet_joint_continuous φ hφ s T p P ρ hc (n-i))

end KS.Stability