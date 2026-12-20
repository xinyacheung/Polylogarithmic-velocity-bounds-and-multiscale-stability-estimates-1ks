import KS.Stability.Estimates.HeightUniformDriftLipschitz
import KS.Stability.PhysicalSpace.ConjugationForm

open Set Filter MeasureTheory
open scoped NNReal Topology

namespace KS.Stability

/-- All coefficients needed by the weak quadratic energy are bounded on an
entire positive physical window, uniformly over the entire real line.
The bound may depend on the background and window. -/
theorem physicalKSHeightWeight_all_line_bounds (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {h θ a c : ℝ}
    (hh : 0 < h) (ha : 0 < a) (hac : a ≤ c) :
    let b := physicalKSHeightWeight φ₀ hφ h θ
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc a c, ∀ x : ℝ,
      |b t x| ≤ B ∧ |deriv (b t) x| ≤ B ∧ |deriv (deriv (b t)) x| ≤ B ∧
        |deriv (fun s => b s x) t| ≤ B := by
  dsimp only
  let b := physicalKSHeightWeight φ₀ hφ h θ
  let H := physicalKSHeight φ₀ hφ
  let Δ := physicalKSHeightGap φ₀ hφ h
  let U := physicalKSHeightSlope φ₀ hφ
  have ha' : 0 < a/2 := half_pos ha
  have hac' : a/2 ≤ c+1 := by linarith
  obtain ⟨L, hL, hspace⟩ := physicalKSHeight_space_lipschitz_on φ₀ hφ ha' hac'
  obtain ⟨K, hK⟩ := physicalKSHeightSlope_uniform_lipschitz φ₀ hφ ha' hac'
  obtain ⟨J, hJ⟩ := physicalKSHeightGap_uniform_time_lipschitz φ₀ hφ hh ha' hac'
  let k := |θ / 2|
  let M := (K : ℝ) + max (K : ℝ) h⁻¹
  let B := k * (h * L^2 / 2 + 2 * L + M + (J : ℝ))
  have hM : 0 ≤ M := add_nonneg K.property (le_max_left _ _ |>.trans' K.property)
  refine ⟨B, by dsimp [B, k]; positivity, ?_⟩
  intro t ht x
  have hti : t ∈ Icc (a/2) (c+1) :=
    ⟨(half_lt_self ha).le.trans ht.1, ht.2.trans (le_add_of_nonneg_right zero_le_one)⟩
  have htt : 0 < t := ha.trans_le ht.1
  let C := twoFootEnvelope (H t) h
  have hH (y : ℝ) := (physicalKSHeight_derivative_laws φ₀ hφ htt y).1
  have hC := twoFootEnvelope_differentiable hh (hspace t hti) hH
  let LN : ℝ≥0 := ⟨L, hL⟩
  have hHL : LipschitzWith LN (H t) := LipschitzWith.of_dist_le_mul fun y z => by
    rw [Real.dist_eq, Real.dist_eq]
    change |H t y - H t z| ≤ L * |y-z|
    exact hspace t hti y z
  have hCL : LipschitzWith LN C := LipschitzWith.of_dist_le_mul fun y z => by
    rw [Real.dist_eq, Real.dist_eq]
    change |C y - C z| ≤ L * |y-z|
    exact twoFootEnvelope_space_lipschitz hh (hspace t hti) y z
  obtain ⟨hpLip, _, _⟩ := twoFootEnvelope_deriv_weak_spatial hh (hspace t hti) hH (hK t hti)
  have heq : deriv (b t) = fun y => (θ / 2) * (U t y - deriv C y) := funext fun y =>
    (((hH y).fun_sub ((hC y).hasDerivAt)).const_mul (θ / 2)).deriv
  have hD (y : ℝ) : |deriv (b t) y| ≤ k * (2 * L) := by
    rw [heq]
    have hUdy := norm_deriv_le_of_lipschitz (x₀ := y) hHL
    have hCdy := norm_deriv_le_of_lipschitz (x₀ := y) hCL
    have hdu : deriv (H t) y = U t y := (hH y).deriv
    rw [hdu, Real.norm_eq_abs] at hUdy
    rw [Real.norm_eq_abs] at hCdy
    change |U t y| ≤ L at hUdy
    change |deriv C y| ≤ L at hCdy
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have htri := abs_add_le (U t y) (-deriv C y)
    rw [← sub_eq_add_neg, abs_neg] at htri
    exact htri.trans (by linarith only [hUdy, hCdy])
  let N : ℝ≥0 := ⟨k * M, mul_nonneg (abs_nonneg _) hM⟩
  have hAL : LipschitzWith N (deriv (b t)) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    have hu := (hK t hti).dist_le_mul y z
    have hp := hpLip.dist_le_mul y z
    change dist (deriv C y) (deriv C z) ≤ max (K : ℝ) h⁻¹ * dist y z at hp
    rw [heq, Real.dist_eq, Real.dist_eq] at *
    change |(θ / 2) * (U t y - deriv C y) - (θ / 2) * (U t z - deriv C z)| ≤
      (k * M) * |y-z|
    rw [← mul_sub, abs_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have h := abs_add_le (U t y - U t z) (-(deriv C y - deriv C z))
    rw [abs_neg] at h
    convert h.trans (add_le_add hu hp) using 1
    · congr 1; ring
    · dsimp [M]; ring
  have hbt : |deriv (fun s => b s x) t| ≤ k * (J : ℝ) := by
    have hbopen : Icc (a/2) (c+1) ∈ 𝓝 t :=
      Icc_mem_nhds ((half_lt_self ha).trans_le ht.1) (ht.2.trans_lt (lt_add_of_pos_right _ zero_lt_one))
    have hj := norm_deriv_le_of_lipschitzOn hbopen (hJ x)
    change |deriv (fun s => (θ / 2) * Δ s x) t| ≤ _
    rw [show deriv (fun s => (θ / 2) * Δ s x) t = (θ / 2) * deriv (fun s => Δ s x) t from
      deriv_const_mul_field (v := fun s => Δ s x) (x := t) (θ / 2)]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hj) (abs_nonneg _)
  have hb₀ : |b t x| ≤ k * (h * L^2 / 2) := by
    have hg := twoFootEnvelope_gap_bound hh (hspace t hti) x
    change |(θ / 2) * Δ t x| ≤ _
    have hΔ : 0 ≤ Δ t x := hg.1
    rw [abs_mul, abs_of_nonneg hΔ]
    exact mul_le_mul_of_nonneg_left hg.2 (abs_nonneg _)
  have hb₂ : |deriv (deriv (b t)) x| ≤ k * M := by
    have hn := norm_deriv_le_of_lipschitz (x₀ := x) hAL
    rw [Real.norm_eq_abs] at hn
    exact hn
  have hg₀ : 0 ≤ h * L^2 / 2 := by positivity
  have hJ₀ : 0 ≤ (J : ℝ) := J.property
  refine ⟨hb₀.trans ?_, (hD x).trans ?_, hb₂.trans ?_, hbt.trans ?_⟩ <;> dsimp only [B]
  all_goals
    apply mul_le_mul_of_nonneg_left
    · linarith only [hL, hM, hJ₀, hg₀]
    · exact abs_nonneg _


end KS.Stability
