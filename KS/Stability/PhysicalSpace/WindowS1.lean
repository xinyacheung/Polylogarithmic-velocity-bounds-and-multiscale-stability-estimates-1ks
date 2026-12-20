import KS.Stability.PhysicalSpace.SchurS1
import KS.Stability.Estimates.SchurScalarGrowth

open Set Filter MeasureTheory
open scoped NNReal BigOperators Function
namespace KS.Stability

/-- Schur occupation of the actual whole-line flow on a window, conditional
on the integrated localized physical energy balance. All inputs share the
same background clocks. No near-block operator bound is supplied. -/
theorem physical_window_from_S1 (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) (k Q : ℝ) (hk : 1 ≤ k) (hQ₀ : 0 ≤ Q)
    (hM : ∀ r ∈ Icc (s : ℝ) ((s : ℝ)+T), ∀ x, |physicalKSHeightSlope φ hφ r x| ≤ k^3)
    (hQ : ∀ r ∈ Icc (s : ℝ) ((s : ℝ)+T), ∀ x, |deriv (physicalKSHeightSlope φ hφ r) x| ≤ Q*k^4)
    (o W : ℝ) (hW : 0 < W) (hwidth : 2*(53+Q)*k^3*(T : ℝ) ≤ W) (hscale : 1 ≤ k*W)
    (B : ℝ → ℝ) (b : ℤ → ℝ → ℝ) (w v gB gb : ℝ) (hw : 0 < w) (hv : 0 ≤ v)
    (hgB : 0 ≤ gB) (hgb : 0 ≤ gb)
    (hB : IntegrableOn B (Ioc 0 (T : ℝ))) (hb : ∀ i, IntegrableOn (b i) (Ioc 0 (T : ℝ)))
    (hB₀ : 0 ≤ᵐ[volume] B) (hb₀ : ∀ i, 0 ≤ᵐ[volume] b i)
    (HB : (∫ t in Ioc 0 (T : ℝ), B t) ≤ gB) (Hb : ∀ i, (∫ t in Ioc 0 (T : ℝ), b i t) ≤ gb)
    (E : realL2Space → ℝ → ℝ) (datum : realL2Space) :
    let S := fun n : ℤ => Ico (o+(n : ℝ)*W) (o+((n : ℝ)+1)*W)
    let θ := Set.projIcc 0 (T : ℝ) T.property
    let U := windowU φ hφ s T hs
    let Y := fun (f : realL2Space) i z => ‖blockProjection (S i) measurableSet_Ico (U f z)‖
    let q := Real.exp (-1/2)
    let D := 2*Real.exp (1/2)*((1-q)⁻¹+(1-q)⁻¹*q)
    let g := gB+gb
    let N := Real.sqrt (((v+D*g)/w)*Real.exp ((1+3/w)*g))
    let p := Real.exp (-1/4)
    let C := (max N (Real.sqrt 2)/p)*((1-p)⁻¹+(1-p)⁻¹*p)
    (∀ f, ContinuousOn (E f) (Icc 0 (T : ℝ))) →
    (∀ f (z : TimeInterval T), w*‖U f z‖^2 ≤ E f z.val ∧ E f z.val ≤ v*‖U f z‖^2) →
    (∀ f (z : TimeInterval T), IntegrableOn (fun u => ∑' i, b i u*(Y f i (θ u))^2) (Ioc 0 z.val) ∧
      E f z.val-E f 0 ≤ (∫ u in Ioc 0 z.val, B u*E f u) +
        ∫ u in Ioc 0 z.val, ∑' i, b i u*(Y f i (θ u))^2) →
    ∀ z : TimeInterval T, E datum z.val-E datum 0 ≤ (v*gB+gb)*(C*C/w)*E datum 0 := by
  intro S θ U Y q D g N p C hEc hweight hS z
  have he (j : ℤ) (x : ℝ) : x ∈ S j ↔ ⌊(x-o)/W⌋ = j := by
    rw [Int.floor_eq_iff,le_div_iff₀ hW,div_lt_iff₀ hW]
    change _ ≤ x ∧ x < _ ↔ _
    constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith
  have hd : Pairwise (Disjoint on S) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x h₁ h₂ => hij (((he i x).mp h₁).symm.trans ((he j x).mp h₂))
  have hc : (⋃ j, S j) = univ := eq_univ_of_forall fun x => mem_iUnion.mpr ⟨_,(he _ x).mpr rfl⟩
  have hinit (f : realL2Space) : U f (initialTime T) = f.val :=
    (unique_physical_l2_flow φ hφ s T hs).exists.choose_spec.2.1 f
  have ho := physical_schur_from_S1 φ hφ s T hs k Q hk hQ₀ hM hQ o W hW hwidth hscale B b
    w v gB gb hw hv hgB hgb hB hb hB₀ hb₀ HB Hb E datum hEc (by
      intro f i t
      obtain ⟨u,hu,_,hmass⟩ := physical_L2_blocks S (fun _ => measurableSet_Ico) hd hc (U f t)
      have hi : u i = blockProjection (S i) measurableSet_Ico (U f t) :=
        Lp.ext ((hu i).trans (block_projection_ae _ _ _).symm)
      have hm := hmass.summable.le_tsum i (fun n _ => sq_nonneg ‖u n‖)
      rw [hmass.tsum_eq,hi] at hm
      exact (mul_le_mul_of_nonneg_left hm hw.le).trans (hweight f t).1) (by
      intro f t
      refine ⟨(hS f t).1,?_⟩
      have hh := (hweight f (initialTime T)).2
      rw [hinit] at hh
      change E f 0 ≤ v*‖f‖^2 at hh
      linarith only [hh,(hS f t).2])
  let μ := volume.restrict (Ioc 0 z.val)
  have hz : Ioc (0:ℝ) z.val ⊆ Ioc 0 T.val := Ioc_subset_Ioc_right z.property.2
  have hBi := hB.mono_set hz
  have hBE : Integrable (fun t => B t*E datum t) μ := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le z.property.1).mp
    apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le z.property.1).mpr hBi).mul_continuousOn
    rw [uIcc_of_le z.property.1]
    exact (hEc datum).mono (Icc_subset_Icc_right z.property.2)
  apply one_window_from_occupation S (fun _ => measurableSet_Ico) hd hc (U datum) μ θ
    continuous_projIcc.measurable b B (E datum) w v gB gb (E datum 0) (E datum z.val) (C*C)
    hw hv hgB hgb (mul_self_nonneg _) hBi (ae_restrict_of_ae hB₀)
    ((setIntegral_mono_set hB (ae_restrict_of_ae hB₀) (Filter.Eventually.of_forall hz)).trans HB)
    hBE (fun n => (hb n).mono_set hz) (fun n => ae_restrict_of_ae (hb₀ n))
    (fun n => (setIntegral_mono_set (hb n) (ae_restrict_of_ae (hb₀ n)) (Filter.Eventually.of_forall hz)).trans (Hb n))
    _ (initialTime T) (hweight datum (initialTime T)).1 ho.1 _ (hS datum z).2
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := z.val))] with u hu
    have H := (hweight datum (θ u)).2
    have hθ : θ u = (⟨u,hu.1.le,hu.2.trans z.property.2⟩ : TimeInterval T) :=
      projIcc_of_mem _ ⟨hu.1.le,hu.2.trans z.property.2⟩
    rwa [show (θ u).val = u by rw [hθ]] at H
  · rw [hinit]
    exact ho.2

end KS.Stability