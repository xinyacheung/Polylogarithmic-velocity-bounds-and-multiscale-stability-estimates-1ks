import KS.Stability.PhysicalSpace.HeightLaw
import KS.Stability.Estimates.TwoFootTimeRegularity
import Mathlib.Analysis.Calculus.MeanValue

open Set MeasureTheory Filter
open scoped NNReal BoundedContinuousFunction

namespace KS.Stability

/-- A fixed positive W34 tail bounds the physical slope uniformly on the whole line. -/
theorem physicalKSHeightSlope_uniform_bound (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {t₀ t₁ : ℝ}
    (ht₀ : 0 < t₀) (h₀₁ : t₀ ≤ t₁) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc t₀ t₁, ∀ x, |physicalKSHeightSlope φ₀ hφ t x| ≤ L := by
  let b : ℝ≥0 := ⟨t₀ / 2, (half_pos ht₀).le⟩
  let T : ℝ≥0 := ⟨t₁ + 1, add_nonneg (ht₀.le.trans h₀₁) zero_le_one⟩
  have hb : 0 < b := half_pos ht₀
  have hbT : b ≤ T := by
    change t₀ / 2 ≤ t₁ + 1
    linarith only [ht₀, h₀₁]
  let Φ := globalHeightRestriction T (globalHeight φ₀ hφ)
  let u := heightSlopeTrajectory T Φ
  let G := mildH2TrajectoryFrom 0 b T hb (h1D1 φ₀) u
  let S : ℝ → ℝ →ᵇ ℂ := fun t =>
    h2Representative0 (G (Set.projIcc (b : ℝ) (T : ℝ) hbT t))
  have hS : Continuous S :=
    h2Representative0.continuous.comp (G.continuous.comp continuous_projIcc)
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image (hS.norm.continuousOn (s := Icc t₀ t₁))
  refine ⟨2 * max 0 B, by positivity, ?_⟩
  intro t ht x
  have htI : t ∈ Icc (b : ℝ) (T : ℝ) :=
    ⟨(half_lt_self ht₀).le.trans ht.1, ht.2.trans (le_add_of_nonneg_right zero_le_one)⟩
  let s : Icc (b : ℝ) (T : ℝ) := ⟨t, htI⟩
  have hspace : (fun y => globalHeightRepresentativeTime φ₀ hφ t y) =
      (h1Representative (Φ (includeTimeIntervalFrom b T s)) : ℝ → ℂ) :=
    congrArg (fun f : ℝ →ᵇ ℂ => (f : ℝ → ℂ))
      (globalHeightRepresentativeTime_restriction_apply φ₀ hφ T (includeTimeIntervalFrom b T s))
  have htail := (heightRepresentative_spatialDerivatives_on_tail b T hb hbT φ₀ Φ
    (globalHeight_schwartzIntegral φ₀ hφ T) s).2 x
  have hrep : iteratedDeriv 1 (fun y => globalHeightRepresentativeTime φ₀ hφ t y) x = S t x := by
    rw [hspace]
    dsimp only [S]
    rw [Set.projIcc_of_mem (a := (b : ℝ)) (b := (T : ℝ)) hbT htI]
    exact htail.1
  have hBt : ‖S t‖ ≤ B := hB (mem_image_of_mem _ ht)
  have hnorm : |(S t x).re| ≤ max 0 B :=
    (Complex.abs_re_le_norm _).trans
      ((BoundedContinuousFunction.norm_coe_le_norm (S t) x).trans (hBt.trans (le_max_right _ _)))
  unfold physicalKSHeightSlope
  rw [hrep, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left hnorm (by norm_num)

/-- The W34 spatial slope bound gives the uniform spatial Lipschitz input to the two-foot law. -/
theorem physicalKSHeight_space_lipschitz_on (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {t₀ t₁ : ℝ}
    (ht₀ : 0 < t₀) (h₀₁ : t₀ ≤ t₁) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc t₀ t₁, ∀ y z,
      |physicalKSHeight φ₀ hφ t y - physicalKSHeight φ₀ hφ t z| ≤ L * |y - z| := by
  obtain ⟨L, hL, hSL⟩ := physicalKSHeightSlope_uniform_bound φ₀ hφ ht₀ h₀₁
  refine ⟨L, hL, ?_⟩
  intro t ht y z
  have hder (w : ℝ) := (physicalKSHeight_derivative_laws φ₀ hφ (ht₀.trans_le ht.1) w).1
  have hnorm : ∀ w ∈ (univ : Set ℝ), ‖physicalKSHeightSlope φ₀ hφ t w‖ ≤ L :=
    fun w _ => by simpa only [Real.norm_eq_abs] using hSL t ht w
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w _ => (hder w).hasDerivWithinAt) hnorm convex_univ (mem_univ z) (mem_univ y)

/-- On a fixed spatial box the continuous W34 time derivative gives a uniform time Lipschitz bound. -/
theorem physicalKSHeight_time_lipschitz_on_box (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {t₀ t₁ x₀ x₁ : ℝ} (ht₀ : 0 < t₀) :
    ∃ K : ℝ≥0, ∀ y ∈ Icc x₀ x₁,
      LipschitzOnWith K (fun t => physicalKSHeight φ₀ hφ t y) (Ioo t₀ t₁) := by
  let D : ℝ × ℝ → ℝ := fun p =>
    2 * (deriv (fun s => globalHeightRepresentativeTime φ₀ hφ s p.2) p.1).re
  have hDpos : ContinuousOn D (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
    have h := continuousOn_deriv_globalHeightRepresentativeTime_joint φ₀ hφ
    exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h)
  have hsub : Icc t₀ t₁ ×ˢ Icc x₀ x₁ ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) :=
    fun _ hp => ⟨ht₀.trans_le hp.1.1, mem_univ _⟩
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image
    ((hDpos.mono hsub).norm)
  let K : ℝ≥0 := ⟨max 0 B, le_max_left _ _⟩
  refine ⟨K, ?_⟩
  intro y hy
  have hder (t : ℝ) (ht : t ∈ Ioo t₀ t₁) :
      HasDerivAt (fun s => physicalKSHeight φ₀ hφ s y) (D (t, y)) t := by
    have hc := ((globalHeightRepresentativeTime_classical_properties φ₀ hφ).1 y).differentiableOn
      (by norm_num)
    have hf := (hc t (ht₀.trans ht.1)).differentiableAt (Ioi_mem_nhds (ht₀.trans ht.1))
    exact hasDerivAt_twiceRe hf.hasDerivAt
  apply (convex_Ioo t₀ t₁).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun t ht => (hder t ht).hasDerivWithinAt)
  intro t ht
  have hBt : ‖D (t, y)‖ ≤ B := hB (mem_image_of_mem _ ⟨⟨ht.1.le, ht.2.le⟩, hy⟩)
  exact_mod_cast hBt.trans (le_max_right 0 B)

/-- The two-foot material identity for the actual W34 solution, at fixed x and almost every time. -/
theorem physicalKSHeight_ae_twoFoot_material_at_fixed_x (φ₀ : H1)
    (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) {h t₀ t₁ : ℝ}
    (hh : 0 < h) (ht₀ : 0 < t₀) (h₀₁ : t₀ ≤ t₁) (x : ℝ) :
    let H := physicalKSHeight φ₀ hφ
    let U := physicalKSHeightSlope φ₀ hφ
    let e := physicalKSHeightLinearTerm φ₀ hφ
    let C := fun t y => twoFootEnvelope (H t) h y
    ∀ᵐ t : ℝ, t ∈ Ioo t₀ t₁ → C t x < H t x →
      ∃ l r : ℝ, l < x ∧ x < r ∧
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
  exact twoFootEnvelope_ae_material_at_fixed_x (L := L) (K := K) hh
    (fun s hs => hL s ⟨hs.1.le, hs.2.le⟩) hK
    (fun t ht y => (physicalKSHeight_derivative_laws φ₀ hφ (ht₀.trans ht.1) y).2)
    (fun t ht y => (physicalKSHeight_derivative_laws φ₀ hφ (ht₀.trans ht.1) y).1)

end KS.Stability
