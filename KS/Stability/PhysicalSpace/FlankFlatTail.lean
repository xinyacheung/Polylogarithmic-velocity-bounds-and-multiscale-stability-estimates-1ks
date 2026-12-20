import KS.Stability.PhysicalSpace.FlankTimeRegularity
import KS.Stability.PhysicalSpace.FlankFourthSpatialDerivative
import KS.Stability.Flanks.FlankProfileDerivativeSupport

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

/-- All true reference derivatives vanish in the strict flat tail
of the profile, in both physical time and space. -/
theorem physicalTwoFlankWeight_flat_tail (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (r : ℝ) (hr : 0 < r)
    {K : ℝ} (hK : 0 < K) {r₀ r₁ : ℝ} (h₀ : 0 ≤ r₀) (h₁ : r₀ < r₁)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    let U := physicalKSHeightSlope φ hφ
    let m := physicalTwoFlankCenter φ hφ r hr
    let a := physicalTwoFlankAmplitude φ hφ r hr K
    let v := fun t x => (U t x-m t x)/a t x
    let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁
    r₁ < |v t x| →
      w t x = 17/20 ∧ deriv (fun s => w s x) t = 0 ∧
        ∀ n : ℕ, 0 < n → iteratedDeriv n (w t) x = 0 := by
  dsimp only
  intro hv
  let U := physicalKSHeightSlope φ hφ
  let m := physicalTwoFlankCenter φ hφ r hr
  let a := physicalTwoFlankAmplitude φ hφ r hr K
  let v := fun t x => (U t x-m t x)/a t x
  let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁
  let ρL := physicalFlankKernel r hr.ne'
  let ρR := physicalFlankKernel (-r) (neg_ne_zero.mpr hr.ne')
  have ha0 : a t x ≠ 0 :=
    (lt_of_lt_of_le hK (physicalTwoFlankAmplitude_ge φ hφ r hr hK t x)).ne'
  have hLx := (physicalKSFlankSample_spatial_jets φ hφ ρL
    (physicalFlankKernel_spec r hr.ne').1 ht 0).1.continuous
  have hRx := (physicalKSFlankSample_spatial_jets φ hφ ρR
    (physicalFlankKernel_spec (-r) (neg_ne_zero.mpr hr.ne')).1 ht 0).1.continuous
  have hmₓ : Continuous (m t) := (hLx.add hRx).div_const 2
  have hbₓ : Continuous (fun y => physicalTwoFlankHalfJump φ hφ r hr t y/K) :=
    ((hLx.sub hRx).div_const 2).div_const K
  have haₓ : Continuous (a t) := continuous_const.mul (flankAmplitudeFloor_contDiff.continuous.comp hbₓ)
  have hVₓ : ContinuousAt (v t) x :=
    (((physicalKSHeightSlope_space_contDiff_four φ hφ ht).continuous.sub hmₓ).continuousAt).div
      haₓ.continuousAt ha0
  have hLt := (physicalKSFlankSample_contDiffOn_time φ hφ (centeredLinearizedHeightKernel ρL x)).continuousOn
  have hRt := (physicalKSFlankSample_contDiffOn_time φ hφ (centeredLinearizedHeightKernel ρR x)).continuousOn
  have hmₜ : ContinuousOn (fun s => m s x) (Ioi 0) := (hLt.add hRt).div_const 2
  have hbₜ : ContinuousOn (fun s => physicalTwoFlankHalfJump φ hφ r hr s x/K) (Ioi 0) :=
    ((hLt.sub hRt).div_const 2).div_const K
  have haₜ : ContinuousOn (fun s => a s x) (Ioi 0) :=
    continuousOn_const.mul (flankAmplitudeFloor_contDiff.continuous.comp_continuousOn hbₜ)
  have hn := Ioi_mem_nhds ht
  have hVₜ : ContinuousAt (fun s => v s x) t :=
    (((physicalKSHeightSlope_contDiffOn_time φ hφ x).continuousOn.sub hmₜ).continuousAt hn).div
      (haₜ.continuousAt hn) ha0
  have hv' : r₁ < |v t x| := hv
  have ex : w t =ᶠ[𝓝 x] fun _ => 17/20 := by
    filter_upwards [(continuous_abs.continuousAt.comp hVₓ).tendsto.eventually
      (Ioi_mem_nhds hv')] with y hy
    exact flankReferenceProfile_on_tail h₀ h₁ hy.le
  have et : (fun s => w s x) =ᶠ[𝓝 t] fun _ => 17/20 := by
    filter_upwards [(continuous_abs.continuousAt.comp hVₜ).tendsto.eventually
      (Ioi_mem_nhds hv')] with y hy
    exact flankReferenceProfile_on_tail h₀ h₁ hy.le
  refine ⟨ex.eq_of_nhds,et.deriv_eq.trans (deriv_const _ _),fun n hN => ?_⟩
  rw [ex.iteratedDeriv_eq n,iteratedDeriv_const]
  simp [hN.ne']


end KS.Stability
