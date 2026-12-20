import KS.Stability.FiniteIntervals.DeepGeometryIntegral

open Set Filter MeasureTheory
open scoped NNReal

namespace KS.Stability

theorem finiteClippedEnvelopeGap_eq_buffer {H : ℝ → ℝ → ℝ}
    {a b u v h L t x : ℝ} (hab : a ≤ b) (huv : u ≤ v) (hh : 0 < h) (hL : 0 ≤ L)
    (ht : t ∈ Icc a b)
    (hx : x ∈ Icc (u+4*h*L) (v-4*h*L))
    (hH : ∀ y ∈ Icc u v, ∀ z ∈ Icc u v, |H t y-H t z| ≤ L*|y-z|) :
    finiteClippedEnvelopeGap H hab huv h (t,x) = H t x-twoFootEnvelopeIn (H t) h u v x := by
  have B : 0 ≤ 4*h*L := by positivity
  have hxI : x ∈ Icc u v := ⟨by linarith only [hx.1,B],by linarith only [hx.2,B]⟩
  dsimp only [finiteClippedEnvelopeGap,Prod.fst,Prod.snd]
  rw [projIcc_of_mem hab ht,projIcc_of_mem huv hxI,
    twoFootEnvelopeIn_eq_clipped_of_buffer hh huv hL hH hx]

/-- The full time-space geometric payment is taken directly against
the same square density on a finite receiving column. No geometric
integrability assumption is needed on that density beyond its mass. -/
theorem finiteDeepColumn_volume_payment {H : ℝ → ℝ → ℝ} {a b u v c d h X θ : ℝ}
    {K L : NNReal} (hab : a ≤ b) (huv : u ≤ v) (hh : 0 < h) (hL : 0 < L)
    (hX : 0 < X) (hθ : 0 ≤ θ)
    (hT : ∀ y ∈ Icc u v, LipschitzOnWith K (fun t => H t y) (Icc a b))
    (hSpace : ∀ t ∈ Icc a b, ∀ y ∈ Icc u v, ∀ z ∈ Icc u v, |H t y-H t z| ≤ (L : ℝ)*|y-z|)
    (hB : Icc c d ⊆ Icc (u+4*h*(L : ℝ)) (v-4*h*(L : ℝ)))
    (Y : ℝ × ℝ → ℝ)
    (hMass : IntegrableOn (fun p => (Y p)^2) (Icc a b ×ˢ Icc c d))
    (hDeep : ∀ t ∈ Icc a b, ∀ x ∈ Icc c d,
      X ≤ H t x-twoFootEnvelopeIn (H t) h u v x) :
    (θ/2*(X^2/(8*h^2*(L : ℝ)^2)))*(∫ p in Icc a b ×ˢ Icc c d,(Y p)^2) ≤
      ∫ p in Icc a b ×ˢ Icc c d,θ/2*finiteClippedEnvelopeGeometry H hab huv h p*(Y p)^2 := by
  let S := Icc a b ×ˢ Icc c d
  let μ : Measure (ℝ × ℝ) := volume.restrict S
  have hL₀ : 0 < (L : ℝ) := hL
  have hMeas := (finiteClippedEnvelopeGeometry_measurable H hab huv hh hT hSpace).2
  have hD : ∀ᵐ p ∂μ, Y p ≠ 0 → X ≤ finiteClippedEnvelopeGap H hab huv h p := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc : MeasurableSet S)] with p hp
    intro _
    rcases p with ⟨t,x⟩
    rw [finiteClippedEnvelopeGap_eq_buffer hab huv hh L.coe_nonneg hp.1 (hB hp.2) (hSpace t hp.1)]
    exact hDeep t hp.1 x hp.2
  exact finiteClippedEnvelopeGeometry_integrated_deep_gap hab huv hh hL₀ hX hSpace μ Y θ hθ hD hMass hMeas


end KS.Stability
