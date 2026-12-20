import KS.Stability.PhysicalSpace.ActualFiniteMaterialAbsorption
import KS.Stability.FiniteIntervals.EnvelopeCurvaturePartition

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators Topology

namespace KS.Stability

/-- An inherited finite layer's second derivative sees the same true
physical q, whichever straight frame describes that layer. The contact
set supplies no additional second derivative. -/
theorem PhysicalFiniteHeightLayer.observe_curvature_ae {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) (p s₀ t c d : ℝ)
    (ht : 0 < t) (hcd : c ≤ d) (htI : t ∈ Icc j.a j.b)
    (hBuf : ∀ x ∈ Icc c d,
      x+p*(t-s₀)-j.speed*(t-j.epoch) ∈
        Ioo (j.u+4*j.age*(j.L : ℝ)) (j.v-4*j.age*(j.L : ℝ))) :
    let b := fun x => j.observe p s₀ x t
    ∀ᵐ x : ℝ, x ∈ Ioo c d →
      deriv (deriv b) x = j.θ/2*(if 0 < j.bareObservation p s₀ t x then
        deriv (physicalKSHeightSlope φ hφ t) (x+p*(t-s₀))+1/j.age else 0) := by
  dsimp only
  let e := p*(t-s₀)-j.speed*(t-j.epoch)
  let H := physicalKSGalileanHeight φ hφ j.speed j.epoch t
  let U := physicalKSGalileanVelocity φ hφ j.speed j.epoch t
  let Δ := fun y => H y-twoFootEnvelopeIn H j.age j.u j.v y
  let v := fun y => y+j.speed*(t-j.epoch)
  let S := physicalKSHeightSlope φ hφ t
  have hU (y : ℝ) : HasDerivAt H (U y) y :=
    hasDerivAt_physicalKSGalileanHeight_space φ hφ j.speed j.epoch t y ht
  have hV : U = fun y => S (v y)-j.speed := rfl
  have hS : ContDiff ℝ 1 S := by
    have H₀ := (globalHeightRepresentativeTime_spatial_and_timePDE φ hφ t ht).1
    have hd₃ : ContDiff ℝ 3 (deriv (fun x => globalHeightRepresentativeTime φ hφ t x)) := H₀.deriv'
    unfold S physicalKSHeightSlope
    rw [iteratedDeriv_one]
    exact contDiff_const.mul (Complex.reCLM.contDiff.comp (hd₃.of_le (by norm_num)))
  have hDU : Differentiable ℝ U := by
    rw [hV]
    exact ((hS.comp (contDiff_id.add contDiff_const)).sub contDiff_const).differentiable (by norm_num)
  obtain ⟨K,hK⟩ := physicalKSHeightSlope_lipschitz φ hφ ht
  have hUL : LipschitzWith K U := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have H := hK.dist_le_mul (v x) (v y)
    rw [Real.dist_eq,Real.dist_eq,show v x-v y=x-y by dsimp [v]; ring] at H
    rw [Real.dist_eq,Real.dist_eq,hV]
    calc
      _ = |S (v x)-S (v y)| := by congr 1; ring
      _ ≤ _ := H
  have hBuf' : Icc (c+e) (d+e) ⊆ Ioo (j.u+4*j.age*(j.L : ℝ)) (j.v-4*j.age*(j.L : ℝ)) := by
    intro y hy
    have H := hBuf (y-e) ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
    rwa [show y-e+p*(t-s₀)-j.speed*(t-j.epoch)=y by dsimp [e]; ring] at H
  have hPart := finiteTwoFoot_gap_second_deriv_ae_on_buffer
    j.huv (add_le_add hcd le_rfl) j.hAge j.L.coe_nonneg (j.spaceLip t htI) hU hDU hUL hBuf'
  have hMP := (measurePreserving_add_right (volume : Measure ℝ) e).quasiMeasurePreserving
  filter_upwards [hMP.ae hPart] with x hx hxi
  have hx' : x+e ∈ Ioo (c+e) (d+e) := ⟨by linarith only [hxi.1],by linarith only [hxi.2]⟩
  have hP := hx hx'
  change deriv (deriv Δ) (x+e) =
    (if 0 < Δ (x+e) then deriv U (x+e)+1/j.age else 0) at hP
  have E : j.bareObservation p s₀ t =ᶠ[𝓝 x] fun y => Δ (y+e) := by
    filter_upwards [Ioo_mem_nhds hxi.1 hxi.2] with y hy
    have hB := hBuf y ⟨hy.1.le,hy.2.le⟩
    unfold PhysicalFiniteHeightLayer.bareObservation
    rw [finiteClippedEnvelopeGap_eq_buffer j.hab j.huv j.hAge j.L.coe_nonneg htI
      ⟨hB.1.le,hB.2.le⟩ (j.spaceLip t htI)]
    change Δ (y+p*(t-s₀)-j.speed*(t-j.epoch)) = Δ (y+e)
    congr 1
    dsimp [e]
    ring
  have hB₂ :
      deriv (deriv (j.bareObservation p s₀ t)) x=deriv (deriv Δ) (x+e) := by
    rw [E.deriv.deriv_eq]
    have E₁ : deriv (fun y => Δ (y+e)) = fun y => deriv Δ (y+e) :=
      funext fun y => deriv_comp_add_const Δ e y
    rw [E₁,deriv_comp_add_const]
  have hSL : deriv U (x+e)=deriv S (x+p*(t-s₀)) := by
    rw [hV]
    change deriv (fun y => S (y+j.speed*(t-j.epoch))-j.speed) (x+e) = _
    rw [deriv_sub_const,deriv_comp_add_const]
    congr 1
    dsimp [e]
    ring
  change deriv (deriv (fun y => j.θ/2*j.bareObservation p s₀ t y)) x = _
  rw [deriv_const_mul_field',deriv_const_mul_field,hB₂,hP,hSL,E.eq_of_nhds]


end KS.Stability
