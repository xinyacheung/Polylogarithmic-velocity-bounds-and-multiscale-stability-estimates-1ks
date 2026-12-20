import KS.Stability.PhysicalSpace.FlankLocalBounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

/-- All centered-velocity jets of the actual two-flank sample use
the same physical flank amplitude and the same dilated kernel. -/
theorem physicalTwoFlank_center_spatial_bound (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (r : ℝ) (hr : 0 < r)
    {t : ℝ} (ht : 0 < t) (x M : ℝ) (hL : ∀ y, r⁻¹*(x-y) ∈ Icc (1 : ℝ) 2 →
      |physicalKSHeightSlope φ hφ t y| ≤ M)
    (hR : ∀ y, (-r)⁻¹*(x-y) ∈ Icc (1 : ℝ) 2 →
      |physicalKSHeightSlope φ hφ t y| ≤ M) (n : ℕ) :
    |iteratedDeriv n (physicalTwoFlankCenter φ hφ r hr t) x| ≤
      M*(r⁻¹)^n*(∫ u, |(schwartzDerivative n unitFlankKernel u).re|) := by
  let ρL := physicalFlankKernel r hr.ne'
  let ρR := physicalFlankKernel (-r) (neg_ne_zero.mpr hr.ne')
  let L := fun y => physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel ρL y) t
  let R := fun y => physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel ρR y) t
  let C := M*(r⁻¹)^n*(∫ u, |(schwartzDerivative n unitFlankKernel u).re|)
  have hL' := physicalFlankSample_scaled_spatial_bound φ hφ r hr.ne' ht n x M hL
  have hR' := physicalFlankSample_scaled_spatial_bound φ hφ (-r) (neg_ne_zero.mpr hr.ne') ht n x M hR
  have hl : |iteratedDeriv n L x| ≤ C := by simpa only [C,L,ρL,abs_of_pos hr] using hL'
  have hr' : |iteratedDeriv n R x| ≤ C := by simpa only [C,R,ρR,abs_neg,abs_of_pos hr] using hR'
  have hLn : ContDiff ℝ n L := (physicalKSFlankSample_spatial_jets φ hφ ρL
    (physicalFlankKernel_spec r hr.ne').1 ht 0).1.of_le (show (n : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
  have hRn : ContDiff ℝ n R := (physicalKSFlankSample_spatial_jets φ hφ ρR
    (physicalFlankKernel_spec (-r) (neg_ne_zero.mpr hr.ne')).1 ht 0).1.of_le
    (show (n : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
  have hEq : physicalTwoFlankCenter φ hφ r hr t = fun y => (2 : ℝ)⁻¹*(L y+R y) := by
    funext y
    change (L y+R y)/2 = _
    rw [div_eq_inv_mul]
  have hAdd : iteratedDeriv n (fun y => L y + R y) x = iteratedDeriv n L x+iteratedDeriv n R x :=
    iteratedDeriv_add hLn.contDiffAt hRn.contDiffAt
  rw [hEq,iteratedDeriv_const_mul_field,hAdd,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]
  change (2 : ℝ)⁻¹*|iteratedDeriv n L x+iteratedDeriv n R x| ≤ C
  have H := (abs_add_le (iteratedDeriv n L x) (iteratedDeriv n R x)).trans (add_le_add hl hr')
  linarith only [H]


end KS.Stability
