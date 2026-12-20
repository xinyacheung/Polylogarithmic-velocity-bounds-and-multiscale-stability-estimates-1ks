import KS.Stability.Flanks.FlankKernelScale
import KS.Stability.PhysicalSpace.LinearizedHeightMollifier

open Set MeasureTheory SchwartzMap

namespace KS.Stability

/-- A fixed real unit-mass kernel strictly inside the positive flank. -/
noncomputable def unitFlankKernel : Schwartz :=
  SchwartzMap.compSubConstCLM ℂ (3/2 : ℝ)
    (physicalLinearizedHeightMollifier (1/4) (by norm_num))

theorem unitFlankKernel_spec :
    HasCompactSupport (unitFlankKernel : ℝ → ℂ) ∧
    (∀ x, (unitFlankKernel x).im = 0) ∧
    (∀ x, 0 ≤ (unitFlankKernel x).re) ∧
    (∫ x, (unitFlankKernel x).re) = 1 ∧
    ∀ x, x ∉ Icc (1 : ℝ) 2 → unitFlankKernel x = 0 := by
  let ρ := physicalLinearizedHeightMollifier (1/4) (by norm_num)
  obtain ⟨_,hIm,hPos,hMass,hSupp⟩ :=
    physicalLinearizedHeightMollifier_spec (1/4) (by norm_num)
  have he (x : ℝ) : unitFlankKernel x = ρ (x-3/2) :=
    SchwartzMap.compSubConstCLM_apply ρ (3/2) x
  have hz : ∀ x, x ∉ Icc (1 : ℝ) 2 → unitFlankKernel x = 0 := by
    intro x hx
    rw [he]
    apply Complex.ext
    · change (ρ (x-3/2)).re = 0
      apply hSupp
      by_contra! h
      exact hx ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩
    · exact hIm _
  refine ⟨exists_compact_iff_hasCompactSupport.mp ⟨Icc 1 2,isCompact_Icc,hz⟩,
    fun x => by rw [he]; exact hIm _,fun x => by rw [he]; exact hPos _,?_,hz⟩
  simp_rw [he]
  rw [integral_sub_right_eq_self (fun x : ℝ => (ρ x).re) (3/2 : ℝ) (μ := volume)]
  exact hMass

/-- Positive signed dilation samples to the left of the observation
point, and negative signed dilation samples to its right. -/
noncomputable def physicalFlankKernel (r : ℝ) (hr : r ≠ 0) : Schwartz :=
  scaleFlankKernel unitFlankKernel r hr

theorem physicalFlankKernel_spec (r : ℝ) (hr : r ≠ 0) :
    HasCompactSupport (physicalFlankKernel r hr : ℝ → ℂ) ∧
    (∀ x, (physicalFlankKernel r hr x).im = 0) ∧
    (∀ x, 0 ≤ (physicalFlankKernel r hr x).re) ∧
    (∫ x, (physicalFlankKernel r hr x).re) = 1 ∧
    ∀ x, r⁻¹*x ∉ Icc (1 : ℝ) 2 → physicalFlankKernel r hr x = 0 := by
  obtain ⟨hc,hi,hpos,hm,hz⟩ := unitFlankKernel_spec
  refine ⟨scaleFlankKernel_hasCompactSupport _ _ _ hc,?_,?_,
    (scaleFlankKernel_mass _ _ _).trans hm,?_⟩
  · intro x
    rw [physicalFlankKernel,scaleFlankKernel_apply,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,hi,mul_zero,zero_mul,add_zero]
  · intro x
    rw [physicalFlankKernel,scaleFlankKernel_apply,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (hpos _)
  · intro x hx
    rw [physicalFlankKernel,scaleFlankKernel_apply,hz _ hx,mul_zero]


end KS.Stability
