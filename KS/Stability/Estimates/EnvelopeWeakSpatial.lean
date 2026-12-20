import KS.Stability.Estimates.EnvelopeSpatialSlope
import KS.Stability.PhysicalSpace.HeightMaterial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

open scoped NNReal BoundedContinuousFunction
open Set MeasureTheory

namespace KS.Stability

/-- The envelope slope is absolutely continuous on every bounded interval. Its almost-everywhere
derivative supplies the second weak spatial derivative through interval integration by parts. -/
theorem twoFootEnvelope_deriv_weak_spatial {H U : ℝ → ℝ} {h L : ℝ}
    (hh : 0 < h) (hLip : ∀ a b, |H a - H b| ≤ L * |a - b|)
    (hU : ∀ y, HasDerivAt H (U y) y) {K : ℝ≥0} (hULip : LipschitzWith K U) :
    let p := deriv (twoFootEnvelope H h)
    let B := max K (⟨h⁻¹, inv_nonneg.mpr hh.le⟩ : ℝ≥0)
    LipschitzWith B p ∧ (∀ x, |deriv p x| ≤ (B : ℝ)) ∧
      ∀ a b : ℝ, AbsolutelyContinuousOnInterval p a b ∧
        IntervalIntegrable (deriv p) volume a b ∧
        (∀ ψ : ℝ → ℝ, AbsolutelyContinuousOnInterval ψ a b →
          (∫ x in a..b, p x * deriv ψ x) =
            p b * ψ b - p a * ψ a - ∫ x in a..b, deriv p x * ψ x) := by
  dsimp only
  let p := deriv (twoFootEnvelope H h)
  let B : ℝ≥0 := max K ⟨h⁻¹, inv_nonneg.mpr hh.le⟩
  have hB : (B : ℝ) = max (K : ℝ) h⁻¹ := rfl
  have hUabs (a b : ℝ) : |U a - U b| ≤ (K : ℝ) * |a - b| := by
    simpa only [Real.dist_eq] using hULip.dist_le_mul a b
  have hp : LipschitzWith B p := LipschitzWith.of_dist_le_mul fun a b => by
    rw [Real.dist_eq, Real.dist_eq, hB]
    exact twoFootEnvelope_deriv_lipschitz_bound hh hLip hU hUabs a b
  refine ⟨hp, fun x => ?_, fun a b => ?_⟩
  · simpa only [Real.norm_eq_abs] using (norm_deriv_le_of_lipschitz (x₀ := x) hp)
  · have ha : AbsolutelyContinuousOnInterval p a b := hp.lipschitzOnWith.absolutelyContinuousOnInterval
    exact ⟨ha, ha.intervalIntegrable_deriv, fun ψ hψ => ha.integral_mul_deriv_eq_deriv_mul hψ⟩

/-- At positive time, the second spatial derivative supplied by the W34 H² tail bounds
the physical slope derivative on the whole real line. -/
theorem physicalKSHeightSlope_lipschitz (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {t : ℝ} (ht : 0 < t) :
    ∃ K : ℝ≥0, LipschitzWith K (physicalKSHeightSlope φ₀ hφ t) := by
  let b : ℝ≥0 := ⟨t / 2, (half_pos ht).le⟩
  let T : ℝ≥0 := ⟨t + 1, add_nonneg ht.le zero_le_one⟩
  have hb : 0 < b := half_pos ht
  have hbT : b ≤ T := by change t / 2 ≤ t + 1; linarith only [ht]
  let Φ := globalHeightRestriction T (globalHeight φ₀ hφ)
  let u := heightSlopeTrajectory T Φ
  let G := mildH2TrajectoryFrom 0 b T hb (h1D1 φ₀) u
  let s : Icc (b : ℝ) (T : ℝ) := ⟨t, (half_lt_self ht).le, le_add_of_nonneg_right zero_le_one⟩
  let F := fun y => globalHeightRepresentativeTime φ₀ hφ t y
  let w := h2Representative1 (G s)
  have hspace : F = (h1Representative (Φ (includeTimeIntervalFrom b T s)) : ℝ → ℂ) :=
    congrArg (fun f : ℝ →ᵇ ℂ => (f : ℝ → ℂ))
      (globalHeightRepresentativeTime_restriction_apply φ₀ hφ T (includeTimeIntervalFrom b T s))
  have hrep : iteratedDeriv 1 F = (h2Representative0 (G s) : ℝ → ℂ) := by
    rw [hspace]
    exact funext fun x => ((heightRepresentative_spatialDerivatives_on_tail b T hb hbT φ₀ Φ
      (globalHeight_schwartzIntegral φ₀ hφ T) s).2 x).1
  have hd (x : ℝ) :
      HasDerivAt (physicalKSHeightSlope φ₀ hφ t) (2 * (w x).re) x := by
    unfold physicalKSHeightSlope
    change HasDerivAt (fun y => 2 * (iteratedDeriv 1 F y).re) (2 * (w x).re) x
    rw [hrep]
    exact hasDerivAt_twiceRe (hasDerivAt_h2Representative0 (G s) x)
  let K : ℝ≥0 := ⟨2 * ‖w‖, by positivity⟩
  have hbound (x : ℝ) : ‖2 * (w x).re‖ ≤ (K : ℝ) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left
      ((Complex.abs_re_le_norm _).trans (BoundedContinuousFunction.norm_coe_le_norm w x))
      (by norm_num)
  refine ⟨K, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
  rw [Real.dist_eq, Real.dist_eq]
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hd x).hasDerivWithinAt) (fun x _ => hbound x)
    convex_univ (mem_univ b) (mem_univ a)

/-- The actual W34 envelope has a locally integrable second weak spatial derivative,
and its slope is globally Lipschitz at each positive time. -/
theorem physicalKSHeight_envelope_weak_spatial (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    let p := deriv (twoFootEnvelope (physicalKSHeight φ₀ hφ t) h)
    ∃ B : ℝ≥0, LipschitzWith B p ∧ (∀ x, |deriv p x| ≤ (B : ℝ)) ∧
      ∀ a b : ℝ, AbsolutelyContinuousOnInterval p a b ∧
        IntervalIntegrable (deriv p) volume a b ∧
        (∀ ψ : ℝ → ℝ, AbsolutelyContinuousOnInterval ψ a b →
          (∫ x in a..b, p x * deriv ψ x) =
            p b * ψ b - p a * ψ a - ∫ x in a..b, deriv p x * ψ x) := by
  dsimp only
  obtain ⟨L, _, hL⟩ := physicalKSHeight_space_lipschitz_on φ₀ hφ ht (le_refl t)
  obtain ⟨K, hK⟩ := physicalKSHeightSlope_lipschitz φ₀ hφ ht
  exact ⟨_, twoFootEnvelope_deriv_weak_spatial hh (hL t ⟨le_rfl, le_rfl⟩)
    (fun x => (physicalKSHeight_derivative_laws φ₀ hφ ht x).1) hK⟩

/-- The actual KS material law with the endpoints of the maximal open gap. -/
theorem physicalKSHeight_ae_gap_component_material_at_fixed_x (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {h t₀ t₁ : ℝ}
    (hh : 0 < h) (ht₀ : 0 < t₀) (h₀₁ : t₀ ≤ t₁) (x : ℝ) :
    let H := physicalKSHeight φ₀ hφ
    let U := physicalKSHeightSlope φ₀ hφ
    let e := physicalKSHeightLinearTerm φ₀ hφ
    let C := fun t y => twoFootEnvelope (H t) h y
    ∀ᵐ t : ℝ, t ∈ Ioo t₀ t₁ → C t x < H t x →
      ∃ l r : ℝ, l < x ∧ x < r ∧ C t l = H t l ∧ C t r = H t r ∧
        (∀ y ∈ Ioo l r, C t y < H t y) ∧
        C t x = twoFootAction (H t) h x l r ((x - l) / (r - l)) ∧
        let w := (x - l) / (r - l)
        let p := liftedChordSlope (H t) h l r - x / h
        let e_c := (1 - w) * e t l + w * e t r
        let dt := e t x - U t x ^ 2 / 2 - deriv (fun s => C s x) t
        let dx := U t x - p
        HasDerivAt (fun s => H s x - C s x) dt t ∧
          HasDerivAt (fun y => H t y - C t y) dx x ∧
          dt + U t x * dx =
            e t x - e_c + (x - l) * (r - x) / (2 * h ^ 2) + (U t x - p) ^ 2 / 2 := by
  dsimp only
  obtain ⟨L, _, hL⟩ := physicalKSHeight_space_lipschitz_on φ₀ hφ ht₀ h₀₁
  obtain ⟨K, hK⟩ := physicalKSHeight_time_lipschitz_on_box φ₀ hφ
    (t₁ := t₁) (x₀ := x - 4 * h * L) (x₁ := x + 4 * h * L) ht₀
  have hLip (s : ℝ) (hs : s ∈ Ioo t₀ t₁) := hL s ⟨hs.1.le, hs.2.le⟩
  filter_upwards [twoFootEnvelope_ae_differentiableAt_time (K := K) (L := L) hh hLip hK]
    with t hdiff
  intro ht hgap
  have hs (y : ℝ) := (physicalKSHeight_derivative_laws φ₀ hφ (ht₀.trans ht.1) y).1
  have htime (y : ℝ) := (physicalKSHeight_derivative_laws φ₀ hφ (ht₀.trans ht.1) y).2
  have hlocal : ∀ᶠ s in nhds t, ∀ y z,
      |physicalKSHeight φ₀ hφ s y - physicalKSHeight φ₀ hφ s z| ≤ L * |y - z| := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using hLip s hs
  obtain ⟨l, r, hl, hr, hcl, hcr, hall, hatt⟩ := twoFootEnvelope_gap_component_feet hh (hLip t ht) hs hgap
  have hp := twoFootEnvelope_hasDerivAt_of_interior_feet hh (hLip t ht) hl hr hatt
  exact ⟨l, r, hl, hr, hcl, hcr, hall, hatt,
    twoFootEnvelope_material_identity hh hlocal hl hr hatt (hdiff ht).hasDerivAt hp htime hs⟩

/-- The height gap also has an absolutely continuous slope. This is the interval weak
integration-by-parts identity for the actual gap used in the material weight. -/
theorem physicalKSHeight_gap_weak_spatial (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    let H := physicalKSHeight φ₀ hφ t
    let Δ := fun y => H y - twoFootEnvelope H h y
    let q := deriv Δ
    ∃ B : ℝ≥0, LipschitzWith B q ∧ (∀ x, |deriv q x| ≤ (B : ℝ)) ∧
      ∀ a b : ℝ, AbsolutelyContinuousOnInterval q a b ∧
        IntervalIntegrable (deriv q) volume a b ∧
        (∀ ψ : ℝ → ℝ, AbsolutelyContinuousOnInterval ψ a b →
          (∫ x in a..b, q x * deriv ψ x) =
            q b * ψ b - q a * ψ a - ∫ x in a..b, deriv q x * ψ x) := by
  dsimp only
  let H := physicalKSHeight φ₀ hφ t
  let U := physicalKSHeightSlope φ₀ hφ t
  let C := twoFootEnvelope H h
  let Δ := fun y => H y - C y
  let q := deriv Δ
  obtain ⟨L, _, hL⟩ := physicalKSHeight_space_lipschitz_on φ₀ hφ ht (le_refl t)
  obtain ⟨K, hK⟩ := physicalKSHeightSlope_lipschitz φ₀ hφ ht
  obtain ⟨B, hB, _, _⟩ := physicalKSHeight_envelope_weak_spatial φ₀ hφ hh ht
  have hH (x : ℝ) : HasDerivAt H (U x) x := (physicalKSHeight_derivative_laws φ₀ hφ ht x).1
  have hC : Differentiable ℝ C := twoFootEnvelope_differentiable hh (hL t ⟨le_rfl, le_rfl⟩) hH
  have hderiv : q = fun x => U x - deriv C x :=
    funext fun x => ((hH x).fun_sub (hC x).hasDerivAt).deriv
  have hq : LipschitzWith (K + B) q := by
    rw [hderiv]
    exact hK.sub hB
  refine ⟨K + B, hq, fun x => ?_, fun a b => ?_⟩
  · simpa only [Real.norm_eq_abs] using (norm_deriv_le_of_lipschitz (x₀ := x) hq)
  · have ha : AbsolutelyContinuousOnInterval q a b := hq.lipschitzOnWith.absolutelyContinuousOnInterval
    exact ⟨ha, ha.intervalIntegrable_deriv, fun ψ hψ => ha.integral_mul_deriv_eq_deriv_mul hψ⟩

end KS.Stability
