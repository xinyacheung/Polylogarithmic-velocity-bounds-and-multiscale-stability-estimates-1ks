import KS.Stability.PhysicalSpace.ActualFiniteAncestorWeight
import KS.Stability.FiniteIntervals.EnvelopeLocalSlope
import KS.Stability.FiniteIntervals.DeepColumnVolume
import KS.Stability.PhysicalSpace.LayerSpatialConjugation

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators Topology

namespace KS.Stability

/-- Each inherited finite layer retains its actual spatial slope in a
child frame. The interval stays inside the same layer's buffer; no
uniform estimate from the wrong ambient rectangle is used. -/
theorem PhysicalFiniteHeightLayer.observe_local_spatial {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) (p s₀ t c d : ℝ)
    (ht : 0 < t) (htI : t ∈ Icc j.a j.b)
    (hBuf : ∀ x ∈ Icc c d,
      x+p*(t-s₀)-j.speed*(t-j.epoch) ∈
        Ioo (j.u+4*j.age*(j.L : ℝ)) (j.v-4*j.age*(j.L : ℝ))) :
    let b := fun x => j.observe p s₀ x t
    (∀ x ∈ Icc c d, DifferentiableAt ℝ b x) ∧
      ∃ L : NNReal, LipschitzOnWith L (deriv b) (Icc c d) := by
  dsimp only
  let H := physicalKSGalileanHeight φ hφ j.speed j.epoch t
  let U := physicalKSGalileanVelocity φ hφ j.speed j.epoch t
  let A := twoFootEnvelopeIn H j.age j.u j.v
  let b := fun x => j.observe p s₀ x t
  let v := fun x => x+p*(t-s₀)-j.speed*(t-j.epoch)
  let D := Ioo (j.u+4*j.age*(j.L : ℝ)) (j.v-4*j.age*(j.L : ℝ))
  obtain ⟨K,hK⟩ := physicalKSHeightSlope_lipschitz φ hφ ht
  have hUL (x y : ℝ) : |U x-U y| ≤ (K : ℝ)*|x-y| := by
    have H := hK.dist_le_mul (x+j.speed*(t-j.epoch)) (y+j.speed*(t-j.epoch))
    rw [Real.dist_eq,Real.dist_eq,show
      (x+j.speed*(t-j.epoch))-(y+j.speed*(t-j.epoch))=x-y by ring] at H
    change |physicalKSHeightSlope φ hφ t (x+j.speed*(t-j.epoch))-j.speed-
        (physicalKSHeightSlope φ hφ t (y+j.speed*(t-j.epoch))-j.speed)| ≤ _
    convert H using 1
    congr 1
    ring
  obtain ⟨hA,hAL⟩ := finiteTwoFoot_local_slope_lipschitz j.huv j.hAge j.L.coe_nonneg
    (j.spaceLip t htI)
    (fun x _ => hasDerivAt_physicalKSGalileanHeight_space φ hφ j.speed j.epoch t x ht)
    (fun x _ y _ => hUL x y)
  have hv (x : ℝ) : HasDerivAt v 1 x := by
    simpa only [id_eq] using
      (((hasDerivAt_id x).add_const (p*(t-s₀))).sub_const (j.speed*(t-j.epoch)))
  have hb (x : ℝ) (hx : x ∈ Icc c d) :
      HasDerivAt b (j.θ/2*(U (v x)-deriv A (v x))) x := by
    have h₀ : v x ∈ D := hBuf x hx
    have h₁ : ∀ᶠ y in 𝓝 (v x), y ∈ D := Ioo_mem_nhds h₀.1 h₀.2
    have hN : ∀ᶠ y in 𝓝 x, v y ∈ D := (hv x).continuousAt.tendsto.eventually h₁
    have dH := hasDerivAt_physicalKSGalileanHeight_space φ hφ j.speed j.epoch t (v x) ht
    have hD := ((dH.fun_sub (hA (v x) h₀).1.hasDerivAt).const_mul (j.θ/2)).comp x (hv x)
    simp only [mul_one] at hD
    apply hD.congr_of_eventuallyEq
    filter_upwards [hN] with y hy
    change j.observe p s₀ y t = (j.θ/2)*(H (v y)-A (v y))
    unfold PhysicalFiniteHeightLayer.observe
    rw [finiteClippedEnvelopeGap_eq_buffer j.hab j.huv j.hAge j.L.coe_nonneg htI
      ⟨hy.1.le,hy.2.le⟩ (j.spaceLip t htI)]
  let K' : NNReal := ⟨|j.θ/2| * ((K : ℝ)+max (K : ℝ) j.age⁻¹),by positivity⟩
  refine ⟨fun x hx => (hb x hx).differentiableAt,K',LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  rw [Real.dist_eq,Real.dist_eq,(hb x hx).deriv,(hb y hy).deriv]
  rw [←mul_sub,abs_mul,show (U (v x)-deriv A (v x))-(U (v y)-deriv A (v y)) =
    (U (v x)-U (v y))-(deriv A (v x)-deriv A (v y)) by ring]
  have hv' : v x-v y=x-y := by dsimp [v]; ring
  have H := (abs_sub _ _).trans (add_le_add (hUL (v x) (v y))
    (hAL (v x) (hBuf x hx) (v y) (hBuf y hy)))
  rw [hv'] at H
  exact (mul_le_mul_of_nonneg_left H (abs_nonneg _)).trans_eq (by
    change |j.θ/2| * ((K : ℝ)*|x-y|+max (K : ℝ) j.age⁻¹*|x-y|) =
      (|j.θ/2| * ((K : ℝ)+max (K : ℝ) j.age⁻¹))*|x-y|
    ring)


end KS.Stability
