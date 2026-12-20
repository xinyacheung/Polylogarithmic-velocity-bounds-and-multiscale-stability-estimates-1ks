import KS.Stability.PhysicalSpace.ActualFiniteShallowColumn

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology

namespace KS.Stability

noncomputable def shallowForesightAction (H : ℝ → ℝ) (τ x y : ℝ) : ℝ :=
  H y+(x-y)^2/(2*τ)

/-- The compact comparison for a true spatial height has a realized foot,
and every foot of no larger action than the actual self action lies
within the physical amplitude-speed bound. -/
theorem finiteForesight_foot_radius {H : ℝ → ℝ} {a b x τ M : ℝ}
    (hτ : 0 < τ) (hM : 0 ≤ M) (hx : x ∈ Icc a b)
    (hH : ∀ y ∈ Icc a b, ∀ z ∈ Icc a b, |H y-H z| ≤ M*|y-z|) :
    ∃ y ∈ Icc a b, (∀ z ∈ Icc a b, shallowForesightAction H τ x y ≤ shallowForesightAction H τ x z) ∧
      ∀ z ∈ Icc a b, shallowForesightAction H τ x z ≤ H x → |z-x| ≤ 2*τ*M := by
  have hc : ContinuousOn H (Icc a b) := by
    let C : NNReal := ⟨M,hM⟩
    exact (show LipschitzOnWith C H (Icc a b) from
      LipschitzOnWith.of_dist_le_mul fun y hy z hz => by
        rw [Real.dist_eq,Real.dist_eq]
        change |H y-H z| ≤ M*|y-z|
        exact hH y hy z hz).continuousOn
  have hA : ContinuousOn (shallowForesightAction H τ x) (Icc a b) :=
    hc.add (((continuous_const.sub continuous_id).pow 2).div_const _).continuousOn
  obtain ⟨y,hy,hMin⟩ := isCompact_Icc.exists_isMinOn ⟨x,hx⟩ hA
  refine ⟨y,hy,hMin,?_⟩
  intro z hz hAct
  have hcost : (x-z)^2/(2*τ) ≤ M*|z-x| := by
    have H := (neg_le_abs (H z-H x)).trans (hH z hz x hx)
    dsimp only [shallowForesightAction] at hAct
    linarith only [H,hAct]
  have hSq : |z-x|^2 ≤ M*|z-x| * (2*τ) := by
    have H := (div_le_iff₀ (by positivity : 0 < 2*τ)).1 hcost
    rw [sq_abs]
    nlinarith only [H]
  by_cases h : |z-x|=0
  · rw [h]; positivity
  · have H : |z-x| * |z-x| ≤ (2*τ*M)*|z-x| := by nlinarith only [hSq]
    exact le_of_mul_le_mul_right H (lt_of_le_of_ne (abs_nonneg _) (fun hz => h hz.symm))


end KS.Stability
