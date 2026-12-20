import KS.Stability.PhysicalSpace.FlankNormalizedSpatialJets
import KS.Stability.Flanks.FlankCompositionJets

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

/-- The spatial fourth-order block uses the jets of the actual
two-flank normalizer. Together with the material identity, this
identifies all slots in the reference potential. -/
theorem physicalTwoFlankWeight_spatial_composition_jets (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (r : ℝ) (hr : 0 < r)
    {K : ℝ} (hK : 0 < K) (r₀ r₁ : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    let U := physicalKSHeightSlope φ hφ t
    let m := physicalTwoFlankCenter φ hφ r hr t
    let a := physicalTwoFlankAmplitude φ hφ r hr K t
    let v := fun y => (U y-m y)/a y
    let F := fun j y => iteratedDeriv j (flankReferenceProfile r₀ r₁) (v y)
    let V := fun j => iteratedDeriv j v
    let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t
    iteratedDeriv 2 w x = F 1 x*V 2 x+F 2 x*(V 1 x)^2 ∧
    iteratedDeriv 4 w x = F 1 x*V 4 x+4*F 2 x*V 1 x*V 3 x+
      3*F 2 x*(V 2 x)^2+6*F 3 x*(V 1 x)^2*V 2 x+F 4 x*(V 1 x)^4 := by
  dsimp only
  let l := physicalFlankKernel r hr.ne'
  let r' := physicalFlankKernel (-r) (neg_ne_zero.mpr hr.ne')
  have hl := (physicalKSFlankSample_spatial_jets φ hφ l
    (physicalFlankKernel_spec r hr.ne').1 ht 0).1.of_le (show (4 : ℕ∞ω) ≤ (⊤ : ℕ∞) by decide)
  have hr' := (physicalKSFlankSample_spatial_jets φ hφ r'
    (physicalFlankKernel_spec (-r) (neg_ne_zero.mpr hr.ne')).1 ht 0).1.of_le
      (show (4 : ℕ∞ω) ≤ (⊤ : ℕ∞) by decide)
  have hm : ContDiff ℝ 4 (physicalTwoFlankCenter φ hφ r hr t) := (hl.add hr').div_const 2
  have hb : ContDiff ℝ 4 (physicalTwoFlankHalfJump φ hφ r hr t) := (hl.sub hr').div_const 2
  have ha : ContDiff ℝ 4 (physicalTwoFlankAmplitude φ hφ r hr K t) :=
    contDiff_const.mul ((flankAmplitudeFloor_contDiff.of_le
      (show (4 : ℕ∞ω) ≤ (⊤ : ℕ∞) by decide)).comp (hb.div_const K))
  exact real_composition_second_fourth _ _
    ((flankReferenceProfile_contDiff r₀ r₁).of_le (show (4 : ℕ∞ω) ≤ (⊤ : ℕ∞) by decide))
    (((physicalKSHeightSlope_space_contDiff_four φ hφ ht).sub hm).div ha
      (fun y => (lt_of_lt_of_le hK (physicalTwoFlankAmplitude_ge φ hφ r hr hK t y)).ne')) x


end KS.Stability
