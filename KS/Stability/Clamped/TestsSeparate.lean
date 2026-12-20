import KS.Stability.Clamped.FiniteBasis
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
open Set Filter MeasureTheory
open scoped ContDiff
namespace KS.Stability

/-- Smooth interior tests determine the full initial L² element, including
for rough initial data. The two endpoints have zero reference measure. -/
theorem clamped_tests_separate (x y : CellL2)
    (h : ∀ v : clampedSubspace,inner ℝ x v.val=inner ℝ y v.val) : x=y := by
  let z := x-y
  have H (v : clampedSubspace) : inner ℝ z v.val=0 := by
    change inner ℝ (x-y) v.val=0
    rw [inner_sub_left,h v,sub_self]
  have haz := (isOpen_Ioo (a := (0:ℝ)) (b := 1)).ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (μ := cellMeasure) (f := (z : ℝ → ℝ))
    (((Lp.memLp z).locallyIntegrable (by norm_num)).locallyIntegrableOn _) (by
      intro g hg hgc hs
      have h0 : (0:ℝ) ∉ tsupport g := fun hz => (lt_irrefl _) (hs hz).1
      have h1 : (1:ℝ) ∉ tsupport g := fun hz => (lt_irrefl _) (hs hz).2
      have hm : MemLp g 2 cellMeasure := hg.continuous.memLp_of_hasCompactSupport hgc
      let v := hm.toLp g
      have hv : v ∈ clampedSubspace := ⟨g,hg.of_le (by simp),image_eq_zero_of_notMem_tsupport h0,
        image_eq_zero_of_notMem_tsupport h1,deriv_of_notMem_tsupport h0,deriv_of_notMem_tsupport h1,
        hm.coeFn_toLp.symm⟩
      have he := H ⟨v,hv⟩
      rw [MeasureTheory.L2.inner_def] at he
      refine (integral_congr_ae ?_).trans he
      filter_upwards [hm.coeFn_toLp] with u hu
      change g u*z u=inner ℝ (z u) (v u)
      rw [Real.inner_apply,← hu]; exact mul_comm _ _)
  have hopen : ∀ᵐ u ∂cellMeasure,u ∈ Ioo (0:ℝ) 1 := by
    dsimp only [cellMeasure]; rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  apply sub_eq_zero.mp
  apply Lp.ext
  filter_upwards [haz,hopen,Lp.coeFn_zero ℝ 2 cellMeasure] with u hu hm hz
  exact (hu hm).trans hz.symm

end KS.Stability