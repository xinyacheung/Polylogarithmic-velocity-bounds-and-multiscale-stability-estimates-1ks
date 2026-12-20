import KS.Stability.Estimates.BufferedSpatialSlopeContinuity
import KS.Stability.FiniteIntervals.DeepColumnVolume
import KS.Stability.FiniteIntervals.EnvelopeLocalSlope

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators Topology

namespace KS.Stability

/-- The finite gap has a jointly continuous spatial slope on a true
buffered open rectangle. The uniform estimate is inherited from the
height slope on the original finite box. -/
theorem finiteClippedEnvelopeGap_buffered_joint_slope {H U : ℝ → ℝ → ℝ}
    {a b u v h K : ℝ} {M L : NNReal} (hab : a ≤ b) (huv : u ≤ v)
    (hh : 0 < h) (hK : 0 ≤ K) {t x : ℝ}
    (ht : t ∈ Ioo a b)
    (hx : x ∈ Ioo (u+4*h*(L : ℝ)) (v-4*h*(L : ℝ)))
    (hH : ∀ τ ∈ Icc a b, ∀ y ∈ Icc u v, ∀ z ∈ Icc u v,
      |H τ y-H τ z| ≤ (L : ℝ)*|y-z|)
    (hT : ∀ y ∈ Icc u v, LipschitzOnWith M (fun τ => H τ y) (Icc a b))
    (hU : ∀ τ ∈ Ioo a b, ∀ y ∈ Ioo u v, HasDerivAt (H τ) (U τ y) y)
    (hUL : ∀ τ ∈ Ioo a b, ∀ y ∈ Ioo u v, ∀ z ∈ Ioo u v,
      |U τ y-U τ z| ≤ K*|y-z|) :
    let f := finiteClippedEnvelopeGap H hab huv h
    let D := fun τ y => deriv (fun z => f (τ,z)) y
    (∀ τ ∈ Ioo a b, ∀ y ∈ Ioo (u+4*h*(L : ℝ)) (v-4*h*(L : ℝ)),
      HasDerivAt (fun z => f (τ,z)) (D τ y) y) ∧
    ContinuousAt (Function.uncurry D) (t,x) := by
  dsimp only
  let f := finiteClippedEnvelopeGap H hab huv h
  let C := fun τ => twoFootEnvelopeIn (H τ) h u v
  let D := fun τ y => deriv (fun z => f (τ,z)) y
  let J := Ioo (u+4*h*(L : ℝ)) (v-4*h*(L : ℝ))
  have hs : J ⊆ Ioo u v := by
    intro y hy
    have H : 0 ≤ 4*h*(L : ℝ) := by positivity
    exact ⟨by linarith only [hy.1,H],by linarith only [hy.2,H]⟩
  have hEnv (τ : ℝ) (hτ : τ ∈ Ioo a b) := finiteTwoFoot_local_slope_lipschitz huv hh
    L.coe_nonneg (hH τ ⟨hτ.1.le,hτ.2.le⟩) (hU τ hτ) (hUL τ hτ)
  have he (τ : ℝ) (hτ : τ ∈ Ioo a b) (y : ℝ) (hy : y ∈ J) :
      HasDerivAt (fun z => f (τ,z)) (U τ y-deriv (C τ) y) y := by
    apply ((hU τ hτ y (hs hy)).fun_sub (((hEnv τ hτ).1 y hy).1.hasDerivAt)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
    exact finiteClippedEnvelopeGap_eq_buffer hab huv hh L.coe_nonneg ⟨hτ.1.le,hτ.2.le⟩
      ⟨hz.1.le,hz.2.le⟩ (hH τ ⟨hτ.1.le,hτ.2.le⟩)
  have hD (τ : ℝ) (hτ : τ ∈ Ioo a b) (y : ℝ) (hy : y ∈ J) :
      HasDerivAt (fun z => f (τ,z)) (D τ y) y :=
    (he τ hτ y hy).differentiableAt.hasDerivAt
  have hLip (τ : ℝ) (hτ : τ ∈ Ioo a b) (y : ℝ) (hy : y ∈ J) (z : ℝ) (hz : z ∈ J) :
      |D τ y-D τ z| ≤ (K+max K h⁻¹)*|y-z| := by
    change |deriv (fun z => f (τ,z)) y-deriv (fun z => f (τ,z)) z| ≤ _
    rw [(he τ hτ y hy).deriv,(he τ hτ z hz).deriv]
    rw [show (U τ y-deriv (C τ) y)-(U τ z-deriv (C τ) z)=
      (U τ y-U τ z)-(deriv (C τ) y-deriv (C τ) z) by ring]
    have h₁ := hUL τ hτ y (hs hy) z (hs hz)
    have h₂ : |deriv (C τ) y-deriv (C τ) z| ≤ max K h⁻¹*|y-z| := (hEnv τ hτ).2 y hy z hz
    exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have hc := (finiteClippedEnvelopeRays_measurable H hab huv hh hT hH).1
  have hC : Continuous (Function.uncurry (fun τ y => f (τ,y))) :=
    hc.congr (by rintro ⟨τ,y⟩; rfl)
  refine ⟨hD,?_⟩
  exact continuousAt_buffered_spatial_slope (F := fun τ y => f (τ,y)) (D := D) (add_nonneg hK (hK.trans (le_max_left _ _)))
    ht hx hC hD hLip


end KS.Stability
