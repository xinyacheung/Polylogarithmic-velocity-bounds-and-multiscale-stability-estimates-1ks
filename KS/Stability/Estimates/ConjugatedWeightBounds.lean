import KS.Stability.PhysicalSpace.LayerSpatialConjugation
import KS.Stability.PhysicalSpace.LinearizedHeightWeakJetCoefficients

open Set Filter MeasureTheory
open scoped NNReal ENNReal BigOperators

namespace KS.Stability

theorem layer_weight_multipliers {k : ℕ} (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (h θ : Fin k → ℝ)
    (hh : ∀ j, 0 < h j) {t : ℝ} (ht : 0 < t) :
    let B := fun x => ∑ j, physicalKSHeightWeight φ hφ (h j) (θ j) t x
    MemLp (fun x => Real.exp (-B x)) ∞ volume ∧ MemLp (deriv B) ∞ volume ∧
      MemLp (deriv (deriv B)) ∞ volume := by
  let b := fun j => physicalKSHeightWeight φ hφ (h j) (θ j) t
  let B := fun x => ∑ j, b j x
  obtain ⟨hb,hder,K,hK⟩ := physicalKSLayerWeight_spatial φ hφ h θ hh ht
  choose C hC hcap using fun j => physicalKSHeightWeight_all_line_bounds φ hφ
    (θ := θ j) (hh j) ht (le_refl t)
  have hB (x : ℝ) : |B x| ≤ ∑ j, C j :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => (hcap j t ⟨le_rfl,le_rfl⟩ x).1)
  have hA (x : ℝ) : |deriv B x| ≤ ∑ j, C j := by
    rw [hder]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => (hcap j t ⟨le_rfl,le_rfl⟩ x).2.1)
  refine ⟨memLp_top_of_bound (Real.continuous_exp.comp hb.continuous.neg).aestronglyMeasurable
    (Real.exp (∑ j, C j)) (Eventually.of_forall fun x => ?_),
    memLp_top_of_bound hK.continuous.aestronglyMeasurable (∑ j, C j) (Eventually.of_forall fun x => ?_),
    memLp_top_of_bound (measurable_deriv _).aestronglyMeasurable (K : ℝ) (Eventually.of_forall fun x => ?_)⟩
  · change ‖Real.exp (-B x)‖ ≤ _
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (hB x))
  · exact (Real.norm_eq_abs _).trans_le (hA x)
  · exact norm_deriv_le_of_lipschitz hK

end KS.Stability
