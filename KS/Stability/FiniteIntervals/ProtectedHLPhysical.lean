import KS.Stability.FiniteIntervals.ProtectedHLEndpoints

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology

namespace KS.Stability

/-- Roots of the protected finite-HL comparison on the original KS height.
Only the actual rectangle amplitude is assumed for these spatial/endpoint
facts. The older protected past is needed later for quantitative residuals. -/
theorem physicalKS_finiteProtectedHL_roots (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch : ℝ)
    {a b u v x M : ℝ} (hab : a<b) (ha : 0<a) (hM : 0≤M)
    (hx : x∈Ioo (u+2*(b-a)*M) (v-2*(b-a)*M))
    (hAmp : ∀ t∈Icc a b,∀ y∈Icc u v,
      |physicalKSGalileanVelocity φ hφ p epoch t y|≤M) :
    let H := physicalKSGalileanHeight φ hφ p epoch
    finiteProtectedHLDeficit H u v a b x a=0 ∧
    Tendsto (finiteProtectedHLDeficit H u v a b x) (𝓝[<] b)
      (𝓝 (H b x-finiteProtectedHLValue (H a) u v (b-a) x)) ∧
    ∀ t∈Ico a b,∃ y∈Ioo u v,
      finiteProtectedHLValue (H t) u v (b-t) x=
        shallowForesightAction (H t) (b-t) x y ∧
      physicalKSGalileanVelocity φ hφ p epoch t y=(x-y)/(b-t) ∧
      |y-x|≤(b-t)*M := by
  intro H
  have hn : 0≤2*(b-a)*M := by positivity
  have hxI : x∈Icc u v := ⟨by linarith only [hx.1,hn],by linarith only [hx.2,hn]⟩
  have hS (t : ℝ) (ht : t∈Icc a b) (y : ℝ) (hy : y∈Icc u v)
      (z : ℝ) (hz : z∈Icc u v) : |H t y-H t z|≤M*|y-z| := by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w _ => (hasDerivAt_physicalKSGalileanHeight_space φ hφ p epoch t w
        (ha.trans_le ht.1)).hasDerivWithinAt)
      (fun w hw => by simpa only [Real.norm_eq_abs] using hAmp t ht w hw)
      (convex_Icc u v) hz hy
  have hc : ContinuousAt (fun t => H t x) b :=
    (hasDerivAt_physicalKSGalileanHeight_time φ hφ p epoch (ha.trans hab) x).continuousAt
  refine ⟨finiteProtectedHLDeficit_initial H u v a b x,
    finiteProtectedHLDeficit_terminal hab hM hxI
      (fun t ht => hS t ⟨ht.1.le,ht.2.le⟩) hc,?_⟩
  intro t ht
  have htI : t∈Icc a b := ⟨ht.1,ht.2.le⟩
  have hτ : 0<b-t := sub_pos.mpr ht.2
  obtain ⟨y,hy,hm,he,_⟩ := finiteProtectedHLValue_attained hτ hM hxI (hS t htI)
  have hage : (b-t)*M≤(b-a)*M :=
    mul_le_mul_of_nonneg_right (sub_le_sub_left ht.1 b) hM
  have hxτ : x∈Ioo (u+2*(b-t)*M) (v-2*(b-t)*M) :=
    ⟨by nlinarith only [hx.1,hage],by nlinarith only [hx.2,hage]⟩
  obtain ⟨hyI,heq,hr⟩ := finiteProtectedHL_minimizer_lock hτ hM hxτ (hS t htI)
    (fun z _ => hasDerivAt_physicalKSGalileanHeight_space φ hφ p epoch t z
      (ha.trans_le ht.1))
    (fun z hz => hAmp t htI z ⟨hz.1.le,hz.2.le⟩) hy hm
  exact ⟨y,hyI,he,heq,hr⟩


end KS.Stability
