import KS.Stability.PhysicalSpace.ActualGalileanRectangleJets
import KS.Stability.Estimates.GalileanHeightRectangleBounds
import KS.Stability.FiniteIntervals.EnvelopeSupportBound

open Set

namespace KS.Stability

/-- The receiving finite envelope supplies an exact bounded
supporting slope. Its frozen parabola remains a lower support on each
past slice, with the displayed true Galilean loss. -/
theorem physicalKS_finite_shallow_support_of_protected_amplitude :
    ∃ B ≥ 1, ∀ (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (p s : ℝ)
      {a b u v h x₀ r : ℝ}, a ≤ b → u ≤ v → 0 < h →
      0 < r → r^2 ≤ 1 → 0 < a-4*r^4 →
      let M := (r^3)⁻¹
      let K := B/r^4+B/r^6+M^2/2
      let H := physicalKSGalileanHeight φ hφ p s
      let D := H b x₀-twoFootEnvelopeIn (H b) h u v x₀
      x₀ ∈ Ioo (u+4*h*M) (v-4*h*M) →
      (∀ t ∈ Icc (a-4*r^4) b, ∀ x ∈ Icc (u-8*r) (v+8*r),
        |physicalKSGalileanVelocity φ hφ p s t x| ≤ M) →
      ∃ q, |q| ≤ M ∧ ∀ t ∈ Icc a b, ∀ x ∈ Icc u v, ∃ E ≥ 0,
        E ≤ D+2*K*(b-t)+2*M*|x-x₀|+(x-x₀)^2/(2*h) ∧
        (∀ y ∈ Icc u v, H t x-E+(q-(x-x₀)/h)*(y-x)-(y-x)^2/(2*h) ≤ H t y) ∧
        H t x-twoFootEnvelopeIn (H t) h u v x ≤ E := by
  obtain ⟨B,hB,HB⟩ := physicalKS_galilean_rectangle_jets_of_protected_amplitude
  refine ⟨B,hB,?_⟩
  intro φ hφ p s a b u v h x₀ r hab huv hh hr hr₁ htime
  dsimp only
  intro h₀ hAmp
  let M := (r^3)⁻¹
  let K := B/r^4+B/r^6+M^2/2
  let H := physicalKSGalileanHeight φ hφ p s
  let D := H b x₀-twoFootEnvelopeIn (H b) h u v x₀
  have hM : 0 < M := by dsimp [M]; positivity
  have ha : 0 < a := htime.trans_le (sub_le_self _ (by positivity))
  have hbi : b ∈ Icc a b := ⟨hab,le_rfl⟩
  have hxI : x₀ ∈ Icc u v := by
    have hQ : 0 ≤ 4*h*M := by positivity
    exact ⟨by linarith only [h₀.1,hQ],by linarith only [h₀.2,hQ]⟩
  have hJ (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) (hx : x ∈ Icc u v) :
      |physicalKSGalileanVelocity φ hφ p s t x| ≤ M ∧
      |deriv (physicalKSHeightSlope φ hφ t) (x+p*(t-s))| ≤ B/r^4 ∧
      |iteratedDeriv 3 (physicalKSHeightSlope φ hφ t) (x+p*(t-s))| ≤ B/r^6 := by
    refine ⟨hAmp t ⟨by linarith only [ht.1,pow_nonneg hr.le 4],ht.2⟩ x
      ⟨by linarith only [hx.1,hr.le],by linarith only [hx.2,hr.le]⟩,?_⟩
    have H := HB φ hφ p s hr hr₁ htime hAmp t ht x hx
    exact ⟨by simpa only [iteratedDeriv_one] using H 1 (by decide),
      by simpa only [] using H 3 (by decide)⟩
  obtain ⟨hS,hT⟩ := physicalKS_galilean_height_rectangle_bounds φ hφ p s ha hJ
  obtain ⟨q,_,hQ⟩ := twoFootEnvelopeIn_has_supporting_parabola huv hh hM (hS b hbi)
    ⟨h₀.1.le,h₀.2.le⟩ (hasDerivAt_physicalKSGalileanHeight_space φ hφ p s b x₀ (ha.trans_le hab))
  have hq := finiteTwoFoot_supporting_slope_abs_le huv hh hM (hS b hbi) h₀ hQ
  have hE (y : ℝ) (hy : y ∈ Icc u v) : H b x₀-D+q*(y-x₀)-(y-x₀)^2/(2*h) ≤ H b y := by
    simpa only [D,sub_sub_cancel] using hQ y hy
  have hT' (t : ℝ) (ht : t ∈ Icc a b) (y : ℝ) (hy : y ∈ Icc u v) :
      |H t y-H b y| ≤ K*(b-t) := by
    simpa only [abs_sub_comm t b,abs_of_nonneg (sub_nonneg.mpr ht.2)] using hT t ht b hbi y hy
  refine ⟨q,hq,?_⟩
  intro t ht x hx
  obtain ⟨E,hE₀,hEB,hEL,hEG⟩ := finiteTwoFoot_frozen_shallow_support hh hab hxI hE hT'
    (fun y hy => hS b hbi y hy x₀ hxI) t ht x hx
  refine ⟨E,hE₀,hEB.trans ?_,hEL,hEG⟩
  change D+2*K*(b-t)+(M+|q|)*|x-x₀|+(x-x₀)^2/(2*h) ≤
    D+2*K*(b-t)+2*M*|x-x₀|+(x-x₀)^2/(2*h)
  nlinarith only [mul_le_mul_of_nonneg_right hq (abs_nonneg (x-x₀))]


end KS.Stability
