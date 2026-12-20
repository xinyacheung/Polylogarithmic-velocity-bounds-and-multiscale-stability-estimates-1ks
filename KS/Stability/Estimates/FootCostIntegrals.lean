import KS.Stability.PhysicalSpace.ActualFootCosts
import KS.Stability.Estimates.ConjugatedActualRegularity

open Set Filter MeasureTheory
open scoped ENNReal BigOperators

namespace KS.Stability

/-- Only the bound on each actual chord is charged to the mass; the
nonnegative geometric integral is retained in the signed energy. -/
theorem foot_cost_integrals {k : ℕ} (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (h θ E : Fin k → ℝ) (hh : ∀ j, 0 < h j) (hθ : ∀ j, 0 ≤ θ j)
    {a c t : ℝ} (ha : 0 < a) (hac : a ≤ c) (ht : t ∈ Icc a c)
    (hE : ∀ j x, ∀ y ∈ Icc (physicalKSLeftFoot φ hφ (h j) hac (t,x))
      (physicalKSRightFoot φ hφ (h j) hac (t,x)), |physicalKSHeightLinearTerm φ hφ t y| ≤ E j)
    (Y : ℝ → ℝ) (hY : MemLp Y 2 volume) :
    let G := fun x => ∑ j, θ j*physicalKSFootGeometry φ hφ (h j) hac (t,x)
    let e := fun x => ∑ j, θ j*physicalKSFootError φ hφ (h j) hac (t,x)
    Integrable (fun x => G x*(Y x)^2) ∧ Integrable (fun x => e x*(Y x)^2) ∧
      0 ≤ ∫ x, G x*(Y x)^2 ∧
      (∫ x, e x*(Y x)^2) ≤ (∑ j, θ j*E j)*(∫ x, (Y x)^2) := by
  let G := fun x => ∑ j, θ j*physicalKSFootGeometry φ hφ (h j) hac (t,x)
  let e := fun x => ∑ j, θ j*physicalKSFootError φ hφ (h j) hac (t,x)
  obtain ⟨L,hL,hLip⟩ := physicalKSHeight_space_lipschitz_on φ hφ ha hac
  have H (j : Fin k) (x : ℝ) := actual_foot_costs φ hφ (hh j) ha hac ht hL (hLip t ht) x
  have hG (x : ℝ) : 0 ≤ G x ∧ G x ≤ ∑ j, θ j*(2*L^2) := by
    exact ⟨Finset.sum_nonneg fun j _ => mul_nonneg (hθ j) (H j x).2.2.2.1,
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (H j x).2.2.2.2.1 (hθ j)⟩
  have he (x : ℝ) : |e x| ≤ ∑ j, θ j*E j := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul,abs_of_nonneg (hθ j)]
    exact mul_le_mul_of_nonneg_left ((H j x).2.2.2.2.2 (E j) (hE j x)) (hθ j)
  have hgM : Measurable G := Finset.measurable_fun_sum _ fun j _ => measurable_const.mul
    ((physicalKSFootGeometry_measurable φ hφ (hh j) ha hac).comp (measurable_const.prodMk measurable_id))
  have heM : Measurable e := Finset.measurable_fun_sum _ fun j _ => measurable_const.mul
    ((physicalKSFootError_measurable φ hφ (hh j) ha hac).comp (measurable_const.prodMk measurable_id))
  have hgB : MemLp G ∞ volume := memLp_top_of_bound hgM.aestronglyMeasurable _
    (Eventually.of_forall fun x => (Real.norm_of_nonneg (hG x).1).trans_le (hG x).2)
  have heB : MemLp e ∞ volume := memLp_top_of_bound heM.aestronglyMeasurable _
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (he x))
  have hs := (memLp_two_iff_integrable_sq hY.aestronglyMeasurable).mp hY
  have hI (f : ℝ → ℝ) (hf : MemLp f ∞ volume) : Integrable (fun x => f x*(Y x)^2) :=
    memLp_one_iff_integrable.mp (hf.fun_mul (memLp_one_iff_integrable.mpr hs))
  refine ⟨hI G hgB,hI e heB,integral_nonneg (fun x => mul_nonneg (hG x).1 (sq_nonneg _)),?_⟩
  rw [← integral_const_mul]
  exact integral_mono (hI e heB) (hs.const_mul _) fun x =>
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans (he x)) (sq_nonneg _)

end KS.Stability
