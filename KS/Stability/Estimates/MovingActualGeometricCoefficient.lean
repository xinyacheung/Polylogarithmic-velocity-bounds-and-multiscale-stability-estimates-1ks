import KS.Stability.PhysicalSpace.ActualFiniteAncestorWeight
import KS.Stability.FiniteIntervals.DeepGeometryIntegral

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ENNReal BigOperators

namespace KS.Stability

/-- The actual observation of any inherited finite layer is jointly
continuous even in the current layer's different physical frame. -/
theorem PhysicalFiniteHeightLayer.observe_joint_continuous {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) (p s₀ : ℝ) :
    Continuous (fun z : ℝ × ℝ => j.observe p s₀ z.2 z.1) := by
  obtain ⟨hC,_,_⟩ := finiteClippedEnvelopeRays_measurable
    (physicalKSGalileanHeight φ hφ j.speed j.epoch) j.hab j.huv j.hAge j.timeLip j.spaceLip
  have hmap : Continuous (fun z : ℝ × ℝ =>
      (z.1,z.2+p*(z.1-s₀)-j.speed*(z.1-j.epoch))) :=
    continuous_fst.prodMk ((continuous_snd.add
      (continuous_const.mul (continuous_fst.sub continuous_const))).sub
      (continuous_const.mul (continuous_fst.sub continuous_const)))
  exact continuous_const.mul (hC.comp hmap)

theorem PhysicalFiniteHeightLayer.observe_nonneg {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) (hθ : 0 ≤ j.θ) (p s₀ x t : ℝ) :
    0 ≤ j.observe p s₀ x t := by
  apply mul_nonneg (div_nonneg hθ (by norm_num))
  exact (twoFootEnvelope_gap_bound j.hAge
    (clipped_height_lipschitz j.huv j.L.coe_nonneg
      (j.spaceLip _ (projIcc j.a j.b j.hab t).property)) _).1

/-- The geometry carried by the actual finite depth and the complete
physical layer weight is an L∞ coefficient for the strong square limit.
The cutoff is at the receiving column; no amplitude or shape bound on
the propagated test is needed. -/
theorem moving_actual_deep_geometry_memLp_top {n : ℕ}
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (p s₀ : ℝ)
    (layer : Fin n → PhysicalFiniteHeightLayer φ hφ) (hθ : ∀ j, 0 ≤ (layer j).θ)
    {a b u v c d h₀ θ₀ X : ℝ} {K L : NNReal} (hab : a ≤ b) (huv : u ≤ v)
    (hh₀ : 0 < h₀) (hθ₀ : 0 ≤ θ₀) (hL : 0 < L) (hX : 0 < X)
    (χ : ℝ → ℝ) (hχ : Measurable χ) (hχB : ∀ x, |χ x| ≤ 1)
    (hTime : ∀ y ∈ Icc u v, LipschitzOnWith K
      (fun t => physicalKSGalileanHeight φ hφ p s₀ t y) (Icc a b))
    (hSpace : ∀ t ∈ Icc a b, ∀ y ∈ Icc u v, ∀ z ∈ Icc u v,
      |physicalKSGalileanHeight φ hφ p s₀ t y-physicalKSGalileanHeight φ hφ p s₀ t z| ≤ (L : ℝ)*|y-z|)
    (hDeep : ∀ z ∈ Ioc a b ×ˢ Icc c d,
      X ≤ finiteClippedEnvelopeGap (physicalKSGalileanHeight φ hφ p s₀) hab huv h₀ z) :
    let H := physicalKSGalileanHeight φ hφ p s₀
    let B := fun z : ℝ × ℝ => (∑ j,(layer j).observe p s₀ z.2 z.1) +
      θ₀/2*finiteClippedEnvelopeGap H hab huv h₀ z
    let C := (Prod.snd ⁻¹' Icc c d).indicator (fun z : ℝ × ℝ =>
      θ₀/2*finiteClippedEnvelopeGeometry H hab huv h₀ z*Real.exp (-2*B z)*(χ z.2)^2)
    MemLp C ∞ ((volume.restrict (Ioc a b)).prod volume) := by
  dsimp only
  let H := physicalKSGalileanHeight φ hφ p s₀
  let f := finiteClippedEnvelopeGap H hab huv h₀
  let G := finiteClippedEnvelopeGeometry H hab huv h₀
  let B := fun z : ℝ × ℝ => (∑ j,(layer j).observe p s₀ z.2 z.1)+θ₀/2*f z
  let C := (Prod.snd ⁻¹' Icc c d).indicator (fun z : ℝ × ℝ => θ₀/2*G z*Real.exp (-2*B z)*(χ z.2)^2)
  let μ := (volume.restrict (Ioc a b)).prod (volume : Measure ℝ)
  obtain ⟨hC,hG⟩ := finiteClippedEnvelopeGeometry_measurable H hab huv hh₀ hTime hSpace
  have hBC : Continuous B := by
    refine (continuous_finsetSum _ (fun j _ => (layer j).observe_joint_continuous p s₀)).add ?_
    exact continuous_const.mul hC
  have hCm : Measurable C := (((measurable_const.mul hG).mul
    (Real.continuous_exp.measurable.comp (measurable_const.mul hBC.measurable))).mul
    ((hχ.comp measurable_snd).pow_const 2)).indicator (measurable_snd measurableSet_Icc)
  have ht : ∀ᵐ z ∂μ, z.1 ∈ Ioc a b := by
    apply (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioc)).2
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Eventually.of_forall fun _ => ht
  apply memLp_top_of_bound hCm.aestronglyMeasurable (θ₀/2*(2*(L : ℝ)^2))
  filter_upwards [ht] with z hz
  change ‖C z‖ ≤ _
  by_cases hx : z.2 ∈ Icc c d
  · have H := hDeep z ⟨hz,hx⟩
    obtain ⟨hg₀,hg₁⟩ := finiteClippedEnvelopeGeometry_of_deep_gap hab huv hh₀
      (show 0 < (L : ℝ) from hL) hX hSpace H
    have hg : 0 ≤ G z := (by positivity : 0 ≤ X^2/(8*h₀^2*(L : ℝ)^2)).trans hg₀
    have hb : 0 ≤ B z := add_nonneg
      (Finset.sum_nonneg fun j _ => (layer j).observe_nonneg (hθ j) p s₀ z.2 z.1)
      (mul_nonneg (by positivity) (hX.le.trans H))
    have he : Real.exp (-2*B z) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hb])
    have hχ₂ : (χ z.2)^2 ≤ 1 := by
      have hh := pow_le_pow_left₀ (abs_nonneg _) (hχB z.2) 2
      simpa only [sq_abs,one_pow] using hh
    have hCz : C z = θ₀/2*G z*Real.exp (-2*B z)*(χ z.2)^2 :=
      indicator_of_mem (show z ∈ Prod.snd ⁻¹' Icc c d from hx) _
    rw [hCz,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    calc
      _ ≤ (θ₀/2*(2*(L : ℝ)^2)*1)*1 :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hg₁ (by positivity)) he (by positivity) (by positivity))
          hχ₂ (by positivity) (by positivity)
      _ = _ := by ring
  · rw [show C z = 0 from indicator_of_notMem (show z ∉ Prod.snd ⁻¹' Icc c d from hx) _,norm_zero]
    positivity


end KS.Stability
