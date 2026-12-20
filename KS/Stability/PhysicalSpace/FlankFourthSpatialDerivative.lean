import KS.Stability.PhysicalSpace.SlopePDE
import KS.Stability.PhysicalSpace.FlankActualCoefficients

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

private theorem continuous_positive_section (G : ℝ × ℝ → ℂ) {t : ℝ} (ht : 0 < t)
    (hG : ContinuousOn G (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) :
    Continuous (fun y : ℝ => G (t,y)) := by
  let p : ℝ → ℝ × ℝ := fun y => (t,y)
  have hc : Continuous p := continuous_const.prodMk continuous_id
  have hm : MapsTo p univ (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    fun y _ => ⟨ht,mem_univ y⟩
  exact continuousOn_univ.mp (hG.comp hc.continuousOn hm)

set_option maxHeartbeats 850000 in
theorem physicalKSHeightSlope_space_contDiff_four (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 4 (physicalKSHeightSlope φ hφ t) := by
  let F := fun y => globalHeightRepresentativeTime φ hφ t y
  have C := (globalHeightRepresentativeTime_spatial_and_timePDE φ hφ t ht).1
  obtain ⟨hc₅,hd₄⟩ := continuousOn_globalHeight_fifthSpatialDerivative φ hφ
  have hC : ContDiff ℝ 5 F := by
    refine (contDiff_iff_iteratedDeriv (n := (5 : ℕ∞))).mpr ⟨?_,?_⟩
    · intro n hn
      have hN : n ≤ 5 := by exact_mod_cast hn
      rcases lt_or_eq_of_le hN with h | rfl
      · exact (contDiff_iff_iteratedDeriv (n := (4 : ℕ∞))).mp C |>.1 n (by exact_mod_cast Nat.le_of_lt_succ h)
      · change Continuous (iteratedDeriv 5 F)
        exact continuous_positive_section (fun p : ℝ × ℝ =>
          iteratedDeriv 5 (fun x => globalHeightRepresentativeTime φ hφ p.1 x) p.2) ht hc₅
    · intro n hn
      have hN : n < 5 := by exact_mod_cast hn
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hN) with h | rfl
      · exact (contDiff_iff_iteratedDeriv (n := (4 : ℕ∞))).mp C |>.2 n (by exact_mod_cast h)
      · exact hd₄ t ht
  have hF : ContDiff ℝ 4 (deriv F) := hC.deriv'
  change ContDiff ℝ 4 (fun y => 2*(iteratedDeriv 1 F y).re)
  rw [iteratedDeriv_one]
  exact contDiff_const.mul (Complex.reCLM.contDiff.comp hF)

theorem physicalTwoFlankWeight_space_contDiff_four (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (r : ℝ) (hr : 0 < r)
    {K : ℝ} (hK : 0 < K) (r₀ r₁ : ℝ) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 4 (physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t) := by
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
  exact ((flankReferenceProfile_contDiff r₀ r₁).of_le
    (show (4 : ℕ∞ω) ≤ (⊤ : ℕ∞) by decide)).comp
      (((physicalKSHeightSlope_space_contDiff_four φ hφ ht).sub hm).div ha
        (fun y => (lt_of_lt_of_le hK (physicalTwoFlankAmplitude_ge φ hφ r hr hK t y)).ne'))


end KS.Stability
