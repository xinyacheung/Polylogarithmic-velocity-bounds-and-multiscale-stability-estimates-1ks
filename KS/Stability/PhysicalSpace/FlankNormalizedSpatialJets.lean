import KS.Stability.PhysicalSpace.FlankFourthSpatialDerivative
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology BigOperators

namespace KS.Stability

/-- The nonstationary spatial normalizer uses precisely the parameter
derivatives of lower-order entries, as follows from v*a=U-m. -/
theorem normalizedSpatial_jet_difference {U m a : ℝ → ℝ} {x : ℝ} {n : ℕ}
    (hU : ContDiff ℝ n U) (hm : ContDiff ℝ n m) (ha : ContDiff ℝ n a)
    (ha0 : ∀ y, a y ≠ 0) :
    let v := fun y => (U y-m y)/a y
    iteratedDeriv n v x-iteratedDeriv n U x/a x =
      (-iteratedDeriv n m x-
        ∑ i ∈ Finset.range n, n.choose i*iteratedDeriv i v x*iteratedDeriv (n-i) a x)/a x := by
  dsimp only
  let v := fun y => (U y-m y)/a y
  have hv : ContDiff ℝ n v := (hU.sub hm).div ha ha0
  have he : v*a = U-m := by
    funext y
    change (U y-m y)/a y*a y = U y-m y
    exact div_mul_cancel₀ _ (ha0 y)
  have H := iteratedDeriv_mul (x := x) hv.contDiffAt ha.contDiffAt
  rw [he,iteratedDeriv_sub hU.contDiffAt hm.contDiffAt,Finset.sum_range_succ] at H
  simp only [Nat.choose_self,Nat.cast_one,one_mul,Nat.sub_self,iteratedDeriv_zero] at H
  change iteratedDeriv n v x-iteratedDeriv n U x/a x =
    (-iteratedDeriv n m x-
      ∑ i ∈ Finset.range n, n.choose i*iteratedDeriv i v x*iteratedDeriv (n-i) a x)/a x
  field_simp [ha0 x]
  linarith

theorem physicalTwoFlank_normalizedSpatial_jet_difference (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (r : ℝ) (hr : 0 < r)
    {K : ℝ} (hK : 0 < K) {t : ℝ} (ht : 0 < t) (x : ℝ) (n : ℕ) (hn : n ≤ 4) :
    let U := physicalKSHeightSlope φ hφ t
    let m := physicalTwoFlankCenter φ hφ r hr t
    let a := physicalTwoFlankAmplitude φ hφ r hr K t
    let v := fun y => (U y-m y)/a y
    iteratedDeriv n v x-iteratedDeriv n U x/a x =
      (-iteratedDeriv n m x-
        ∑ i ∈ Finset.range n, n.choose i*iteratedDeriv i v x*iteratedDeriv (n-i) a x)/a x := by
  dsimp only
  let l := physicalFlankKernel r hr.ne'
  let r' := physicalFlankKernel (-r) (neg_ne_zero.mpr hr.ne')
  have hl := (physicalKSFlankSample_spatial_jets φ hφ l
    (physicalFlankKernel_spec r hr.ne').1 ht 0).1.of_le (show (n : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
  have hr' := (physicalKSFlankSample_spatial_jets φ hφ r'
    (physicalFlankKernel_spec (-r) (neg_ne_zero.mpr hr.ne')).1 ht 0).1.of_le
      (show (n : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
  have hm : ContDiff ℝ n (physicalTwoFlankCenter φ hφ r hr t) := (hl.add hr').div_const 2
  have hb : ContDiff ℝ n (physicalTwoFlankHalfJump φ hφ r hr t) := (hl.sub hr').div_const 2
  have ha : ContDiff ℝ n (physicalTwoFlankAmplitude φ hφ r hr K t) :=
    contDiff_const.mul ((flankAmplitudeFloor_contDiff.of_le
      (show (n : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)).comp (hb.div_const K))
  exact normalizedSpatial_jet_difference
    ((physicalKSHeightSlope_space_contDiff_four φ hφ ht).of_le (by exact_mod_cast hn)) hm ha
    (fun y => (lt_of_lt_of_le hK (physicalTwoFlankAmplitude_ge φ hφ r hr hK t y)).ne')


end KS.Stability
