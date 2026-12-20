import KS.Stability.PhysicalSpace.LinearizedHeightWeakJetCoefficients
import KS.Stability.Estimates.LayeredMaterial

open MeasureTheory Set Filter
open scoped BigOperators

namespace KS.Stability

/-- Sum the actual single-layer material derivatives on a common physical slab.
The transport velocity is the same in all layers. -/
theorem layer_weight_material {k : ℕ} (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (h θ : Fin k → ℝ)
    (hh : ∀ j, 0 < h j) {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) :
    let b := fun j => physicalKSHeightWeight φ hφ (h j) (θ j)
    let B := fun t x => ∑ j, b j t x
    let U := physicalKSHeightSlope φ hφ
    ∀ᵐ p ∂(volume.prod volume : Measure (ℝ × ℝ)), p.1 ∈ Ioo a c →
      deriv (fun s => B s p.2) p.1 + U p.1 p.2 * deriv (B p.1) p.2 =
        ∑ j, (θ j/2) * (physicalKSHeightLinearTerm φ hφ p.1 p.2 -
          physicalKSFootError φ hφ (h j) hac p + physicalKSFootGeometry φ hφ (h j) hac p +
          deriv (physicalKSHeightGap φ hφ (h j) p.1) p.2 ^ 2 / 2) := by
  dsimp only
  let b := fun j => physicalKSHeightWeight φ hφ (h j) (θ j)
  have hm := ae_all_iff.mpr (fun j => physicalKSHeightWeight_material_ae φ hφ (θ := θ j) (hh j) ha hac)
  have hd := ae_all_iff.mpr (fun j => physicalKSHeightGap_ae_prod_time_differentiable φ hφ (hh j) ha hac)
  filter_upwards [hm,hd] with p hmp hdp
  intro ht
  have dt (j : Fin k) : DifferentiableAt ℝ (fun s => b j s p.2) p.1 :=
    ((hdp j ht).const_mul (θ j/2))
  have dx (j : Fin k) : Differentiable ℝ (b j p.1) :=
    (physicalKSHeightWeight_first_weak_derivative φ hφ (θ := θ j) (hh j) (ha.trans ht.1)).choose_spec.1
  rw [deriv_fun_sum (fun j _ => dt j), deriv_fun_sum (fun j _ => dx j p.2),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => hmp j ht


/-- Identify the second spatial derivative of the sum with the sum of the
measurable representatives, including at a.e. contact point of each layer. -/
theorem layer_weight_second {k : ℕ} (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (h θ : Fin k → ℝ)
    (hh : ∀ j, 0 < h j) {a c t : ℝ} (ha : 0 < a) (hac : a ≤ c) (ht : t ∈ Icc a c) :
    let b := fun j => physicalKSHeightWeight φ hφ (h j) (θ j) t
    let F := fun j => physicalWeakJetCoefficients φ hφ (h j) (θ j) hac
    deriv (deriv (fun x => ∑ j, b j x)) =ᵐ[volume]
      fun x => ∑ j, (F j).2.2.1 (t,x) := by
  dsimp only
  let b := fun j => physicalKSHeightWeight φ hφ (h j) (θ j) t
  have hD (j : Fin k) := physicalKSHeightWeight_first_weak_derivative φ hφ (θ := θ j)
    (hh j) (ha.trans_le ht.1)
  have hfirst : deriv (fun x => ∑ j, b j x) = fun x => ∑ j, deriv (b j) x :=
    funext fun x => deriv_fun_sum (fun j _ => (hD j).choose_spec.1 x)
  rw [hfirst]
  have hq := ae_all_iff.mpr (fun j => (hD j).choose_spec.2.ae_differentiableAt_real)
  have he := ae_all_iff.mpr (fun j => physicalWeakJetCoefficients_second_ae_space φ hφ
    (θ := θ j) (hh j) ha hac ht)
  filter_upwards [hq,he] with x hx hx'
  rw [deriv_fun_sum (fun j _ => hx j)]
  exact Finset.sum_congr rfl fun j _ => hx' j


/-- In the total potential the compression term q/2 occurs exactly once. -/
theorem layer_signed_potential {k : ℕ} (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (h θ : Fin k → ℝ)
    (hh : ∀ j, 0 < h j) {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) :
    let b := fun j => physicalKSHeightWeight φ hφ (h j) (θ j)
    let B := fun t x => ∑ j, b j t x
    let U := physicalKSHeightSlope φ hφ
    let F := fun j => physicalWeakJetCoefficients φ hφ (h j) (θ j) hac
    ∀ᵐ p ∂(volume.prod volume : Measure (ℝ × ℝ)), p.1 ∈ Ioo a c →
      deriv (U p.1) p.2/2 - (deriv (fun s => B s p.2) p.1 + U p.1 p.2 * deriv (B p.1) p.2) =
      deriv (U p.1) p.2/2 - ∑ j, (deriv (U p.1) p.2/2 - (F j).2.2.2 p) := by
  dsimp only
  filter_upwards [layer_weight_material φ hφ h θ hh ha hac] with p hp
  intro ht
  rw [hp ht]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hj := (physicalWeakJetCoefficients_on_window φ hφ (h j) (θ j) hac
    (show p.1 ∈ Icc a c from ⟨ht.1.le,ht.2.le⟩) p.2).2.2
  rw [show p = (p.1,p.2) from rfl, hj]
  ring


/-- Absorb the true quartic slope of the total weight, keeping the cross terms
and the geometric source at its original sign and coefficient. -/
theorem physical_layer_quartic {k : ℕ} (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (h θ V : Fin k → ℝ)
    (hh : ∀ j, 0 < h j) (hθ : ∀ j, 0 ≤ θ j) (hV : ∀ j, 0 ≤ V j)
    {t : ℝ} (ht : 0 < t) (x C G : ℝ)
    (hd : ∀ j, |deriv (physicalKSHeightGap φ hφ (h j) t) x| ≤ C * V j)
    (hbudget : 513 * C^2 * (∑ j, θ j * V j ^ (2/3 : ℝ))^3 ≤ 2) :
    let B := fun y => ∑ j, physicalKSHeightWeight φ hφ (h j) (θ j) t y
    let D := ∑ j, θ j * deriv (physicalKSHeightGap φ hφ (h j) t) x ^ 2
    (-(D/4) - G + 513 * deriv B x ^ 4 ≤ -(D/8) - G) := by
  let d := fun j => deriv (physicalKSHeightGap φ hφ (h j) t) x
  let b := fun j => physicalKSHeightWeight φ hφ (h j) (θ j) t
  have hsum : deriv (fun y => ∑ j, b j y) x = (∑ j, θ j*d j)/2 := by
    rw [deriv_fun_sum (fun j _ => (physicalKSHeightWeight_first_weak_derivative φ hφ
      (θ := θ j) (hh j) ht).choose_spec.1 x), Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    change deriv (fun y => (θ j/2)*physicalKSHeightGap φ hφ (h j) t y) x = _
    rw [deriv_const_mul_field]
    dsimp only [d]
    ring
  have H := layeredMaterial_joint_absorption Finset.univ θ d V (C := C) (C₄ := 513)
    (C₂ := 0) (k := 0) (G := G) (fun j _ => hθ j) (fun j _ => hV j) (fun j _ => hd j)
    (by norm_num) (le_refl 0) (by simpa using hbudget)
  dsimp only
  rw [hsum]
  simpa only [zero_mul,add_zero] using H


/-- Curvature bound of the total weight, with the original amplitude and
inverse-length costs and all contact indicators included. -/
theorem layer_curvature_budget {k : ℕ} (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (h θ : Fin k → ℝ)
    (hh : ∀ j, 0 < h j) (hθ : ∀ j, 0 ≤ θ j) {t : ℝ} (ht : 0 < t)
    (Q : ℝ) (hq : ∀ x, |deriv (physicalKSHeightSlope φ hφ t) x| ≤ Q) :
    let B := fun x => ∑ j, physicalKSHeightWeight φ hφ (h j) (θ j) t x
    ∀ᵐ x ∂volume, (deriv (deriv B) x)^2 ≤
      (((∑ j, θ j) * Q)^2 + (∑ j, θ j / h j)^2)/2 := by
  dsimp only
  let F := fun j => physicalWeakJetCoefficients φ hφ (h j) (θ j) (le_refl t)
  have hQ : 0 ≤ Q := (abs_nonneg _).trans (hq 0)
  filter_upwards [layer_weight_second φ hφ h θ hh ht (le_refl t) ⟨le_rfl,le_rfl⟩] with x hx
  rw [hx]
  have hj (j : Fin k) : |(F j).2.2.1 (t,x)| ≤ (θ j*Q + θ j/h j)/2 := by
    simp only [F,physicalWeakJetCoefficients,clampedPhysicalKSHeightGap,Function.uncurry,
      Set.projIcc_of_mem (le_refl t) (show t ∈ Icc t t from ⟨le_rfl,le_rfl⟩)]
    change |(θ j/2)*(if 0 < physicalKSHeightGap φ hφ (h j) t x then
      deriv (physicalKSHeightSlope φ hφ t) x + 1/h j else 0)| ≤ _
    rw [abs_mul, abs_of_nonneg (div_nonneg (hθ j) (by norm_num))]
    have H : |(if 0 < physicalKSHeightGap φ hφ (h j) t x then
      deriv (physicalKSHeightSlope φ hφ t) x + 1/h j else 0)| ≤ Q + 1/h j := by
      split_ifs
      · exact (abs_add_le _ _).trans (add_le_add (hq x) (le_of_eq (abs_of_pos (one_div_pos.mpr (hh j)))))
      · rw [abs_zero]
        exact add_nonneg hQ (one_div_pos.mpr (hh j)).le
    exact (mul_le_mul_of_nonneg_left H (div_nonneg (hθ j) (by norm_num))).trans_eq (by ring)
  let X := (∑ j, θ j)*Q
  let Y := ∑ j, θ j / h j
  have hb : |∑ j, (F j).2.2.1 (t,x)| ≤ (X+Y)/2 := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_sum (fun j _ => hj j)).trans_eq
    simp only [X,Y,← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_mul]
  have hs := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hs
  change (∑ j, (F j).2.2.1 (t,x))^2 ≤ (X^2 + Y^2)/2
  nlinarith only [hs,sq_nonneg (X-Y)]


end KS.Stability
