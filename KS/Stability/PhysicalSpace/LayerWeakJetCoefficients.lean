import KS.Stability.PhysicalSpace.LayerSpatialConjugation
import KS.Stability.PhysicalSpace.LinearizedHeightWeakJetCoefficients
import KS.Stability.FiniteIntervals.LayerWeight

open Set Filter MeasureTheory
open scoped NNReal BigOperators

namespace KS.Stability

/-- One coefficient tuple for the finite-layer energy. The zero layer
provides the single background pressure q/2, even if there are no layers. -/
noncomputable def physicalLayerWeakJetCoefficients {k : ℕ} (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (h θ : Fin k → ℝ) {a c : ℝ} (hac : a ≤ c) :=
  let q := (physicalWeakJetCoefficients φ hφ 1 0 hac).2.2.2
  let F := fun j => physicalWeakJetCoefficients φ hφ (h j) (θ j) hac
  (fun p => ∑ j, (F j).1 p, fun p => ∑ j, (F j).2.1 p,
    fun p => ∑ j, (F j).2.2.1 p, fun p => q p - ∑ j, (q p - (F j).2.2.2 p))

private theorem measurable_fin_sum {κ α : Type*} [Fintype κ] [MeasurableSpace α]
    (f : κ → α → ℝ) (hf : ∀ j, Measurable (f j)) :
    Measurable (fun x => ∑ j, f j x) := by
  classical
  have H (s : Finset κ) : Measurable (fun x => ∑ j ∈ s, f j x) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (measurable_const (a := (0 : ℝ)))
    | insert j u hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hf j).add ih
  exact H Finset.univ

theorem physicalLayerWeakJetCoefficients_measurable {k : ℕ} (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (h θ : Fin k → ℝ)
    (hh : ∀ j, 0 < h j) {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) :
    let F := physicalLayerWeakJetCoefficients φ hφ h θ hac
    Measurable F.1 ∧ Measurable F.2.1 ∧ Measurable F.2.2.1 ∧ Measurable F.2.2.2 := by
  have H (j : Fin k) := physicalWeakJetCoefficients_measurable φ hφ (θ := θ j) (hh j) ha hac
  have hq := (physicalWeakJetCoefficients_measurable φ hφ (θ := 0)
    (show (0 : ℝ) < 1 by norm_num) ha hac).2.2.2
  exact ⟨measurable_fin_sum _ (fun j => (H j).1),
    measurable_fin_sum _ (fun j => (H j).2.1),measurable_fin_sum _ (fun j => (H j).2.2.1),
    hq.sub (measurable_fin_sum _ (fun j => hq.sub (H j).2.2.2))⟩

set_option maxHeartbeats 1300000 in
theorem physicalLayerWeakJetCoefficients_on_window {k : ℕ} (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (h θ : Fin k → ℝ)
    (hh : ∀ j, 0 < h j) {a c t : ℝ} (ha : 0 < a) (hac : a ≤ c)
    (ht : t ∈ Icc a c) :
    let F := physicalLayerWeakJetCoefficients φ hφ h θ hac
    let B := fun x => ∑ j, physicalKSHeightWeight φ hφ (h j) (θ j) t x
    let U := physicalKSHeightSlope φ hφ
    (∀ x, F.1 (t,x) = B x ∧ F.2.1 (t,x) = deriv B x ∧
      F.2.2.2 (t,x) = deriv (U t) x/2 - ∑ j, (θ j/2) *
        (physicalKSHeightLinearTerm φ hφ t x - physicalKSFootError φ hφ (h j) hac (t,x) +
          physicalKSFootGeometry φ hφ (h j) hac (t,x) +
          deriv (physicalKSHeightGap φ hφ (h j) t) x ^ 2/2)) ∧
    deriv (deriv B) =ᵐ[volume] fun x => F.2.2.1 (t,x) := by
  dsimp only
  refine ⟨?_, layer_weight_second φ hφ h θ hh ha hac ht⟩
  intro x
  have H (j : Fin k) := physicalWeakJetCoefficients_on_window φ hφ (h j) (θ j) hac ht x
  have hq := (physicalWeakJetCoefficients_on_window φ hφ 1 0 hac ht x).2.2
  simp only [zero_div,zero_mul,sub_zero] at hq
  have hB := (physicalKSLayerWeight_spatial φ hφ h θ hh (ha.trans_le ht.1)).2.1 x
  dsimp only [physicalLayerWeakJetCoefficients] 
  refine ⟨Finset.sum_congr rfl fun j _ => (H j).1,?_,?_⟩
  · rw [hB]
    exact Finset.sum_congr rfl fun j _ => (H j).2.1
  · rw [hq]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [(H j).2.2]
    ring

private theorem abs_finite_sum_le {κ : Type*} [Fintype κ] (x C : κ → ℝ)
    (h : ∀ j, |x j| ≤ C j) : |∑ j, x j| ≤ ∑ j, C j := by
  rw [← Real.norm_eq_abs]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by simpa only [Real.norm_eq_abs] using h j)

theorem physicalLayerWeakJetCoefficients_ae_bounded {k : ℕ} (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (h θ : Fin k → ℝ)
    (hh : ∀ j, 0 < h j) {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) :
    let F := physicalLayerWeakJetCoefficients φ hφ h θ hac
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ p ∂((volume.restrict (Ioc a c)).prod (volume : Measure ℝ)),
      |F.1 p| ≤ B ∧ |F.2.1 p| ≤ B ∧ |F.2.2.1 p| ≤ B ∧ |F.2.2.2 p| ≤ B := by
  dsimp only
  let μ := ((volume : Measure ℝ).restrict (Ioc a c)).prod (volume : Measure ℝ)
  let q := (physicalWeakJetCoefficients φ hφ 1 0 hac).2.2.2
  let F := fun j => physicalWeakJetCoefficients φ hφ (h j) (θ j) hac
  choose D hD hCap using (fun j : Fin k =>
    physicalWeakJetCoefficients_ae_bounded φ hφ (θ := θ j) (hh j) ha hac)
  obtain ⟨C,hC,hq⟩ := physicalWeakJetCoefficients_ae_bounded φ hφ (θ := 0)
    (show (0 : ℝ) < 1 by norm_num) ha hac
  let B := C + ∑ j, (C+D j)
  have hB : 0 ≤ B := add_nonneg hC (Finset.sum_nonneg fun j _ => add_nonneg hC (hD j))
  have hsum : (∑ j, D j) ≤ B :=
    ((Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin k))) =>
      le_add_of_nonneg_left (a := D j) hC)).trans (le_add_of_nonneg_left hC)
  have hAll : ∀ᵐ p ∂μ, ∀ j, |(F j).1 p| ≤ D j ∧ |(F j).2.1 p| ≤ D j ∧
      |(F j).2.2.1 p| ≤ D j ∧ |(F j).2.2.2 p| ≤ D j := by
    simpa only [Finset.mem_univ,true_implies] using
      (Filter.eventually_all_finset (Finset.univ : Finset (Fin k))).2 (fun j _ => hCap j)
  refine ⟨B,hB,?_⟩
  filter_upwards [hAll,hq] with p hp hpq
  change |∑ j, (F j).1 p| ≤ B ∧ |∑ j, (F j).2.1 p| ≤ B ∧
    |∑ j, (F j).2.2.1 p| ≤ B ∧ |q p - ∑ j, (q p-(F j).2.2.2 p)| ≤ B
  have hq' : |q p| ≤ C := hpq.2.2.2
  refine ⟨(abs_finite_sum_le _ D fun j => (hp j).1).trans hsum,
    (abs_finite_sum_le _ D fun j => (hp j).2.1).trans hsum,
    (abs_finite_sum_le _ D fun j => (hp j).2.2.1).trans hsum,?_⟩
  exact (abs_sub _ _).trans (add_le_add hq'
    (abs_finite_sum_le _ _ fun j => (abs_sub _ _).trans (add_le_add hq' (hp j).2.2.2)))


end KS.Stability