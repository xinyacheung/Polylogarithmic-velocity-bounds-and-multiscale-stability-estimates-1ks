import KS.Stability.FiniteIntervals.ProtectedHLParabola

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology

namespace KS.Stability

/-- A minimum of the actual finite infimum lifts to a genuine spacetime
contact. No regularity or selection of the minimizing foot is used. -/
theorem finiteProtectedHL_minimum_lifts {H : ℝ → ℝ → ℝ} {I : ℝ → ℝ}
    {u v a b x M t y : ℝ} (hM : 0≤M) (hx : x∈Icc u v)
    (ht : t∈Ioo a b) (hy : y∈Ioo u v)
    (hS : ∀ s∈Ioo a b,∀ z∈Icc u v,∀ w∈Icc u v,|H s z-H s w|≤M*|z-w|)
    (hfoot : finiteProtectedHLValue (H t) u v (b-t) x=
      shallowForesightAction (H t) (b-t) x y)
    (hm : IsMinOn (fun s => finiteProtectedHLClosedDeficit H u v a b x s+I s)
      (Icc a b) t) :
    IsLocalMin (fun z : ℝ × ℝ => H z.1 z.2-
      finiteProtectedHLParabola (finiteProtectedHLValue (H a) u v (b-a) x)
        b x I z.1 z.2) (t,y) := by
  have hp : IsMinOn (fun z : ℝ × ℝ => H z.1 z.2-
      finiteProtectedHLParabola (finiteProtectedHLValue (H a) u v (b-a) x)
        b x I z.1 z.2) (Ioo a b ×ˢ Icc u v) (t,y) := by
    intro z hz
    obtain ⟨w,hw,hmin,he,_⟩ := finiteProtectedHLValue_attained
      (sub_pos.mpr hz.1.2) hM hx (hS z.1 hz.1)
    have hq : finiteProtectedHLValue (H z.1) u v (b-z.1) x≤
        shallowForesightAction (H z.1) (b-z.1) x z.2 := by rw [he]; exact hmin z.2 hz.2
    have hh := hm ⟨hz.1.1.le,hz.1.2.le⟩
    change finiteProtectedHLClosedDeficit H u v a b x t+I t≤
      finiteProtectedHLClosedDeficit H u v a b x z.1+I z.1 at hh
    simp only [finiteProtectedHLClosedDeficit,ite_eq_right ht.2.ne,
      ite_eq_right hz.1.2.ne,finiteProtectedHLDeficit] at hh
    rw [hfoot] at hh
    unfold shallowForesightAction at hh hq
    change H t y-finiteProtectedHLParabola _ b x I t y ≤
      H z.1 z.2-finiteProtectedHLParabola _ b x I z.1 z.2
    unfold finiteProtectedHLParabola
    have hyq : (y-x)^2=(x-y)^2 := by ring
    have hzq : (z.2-x)^2=(x-z.2)^2 := by ring
    rw [hyq,hzq]
    linarith only [hh,hq]
  exact hp.isLocalMin (prod_mem_nhds (Ioo_mem_nhds ht.1 ht.2) (Icc_mem_nhds hy.1 hy.2))

/-- An excessive lower comparison error on a true KS finite rectangle
forces a true interior backward-parabola contact with D=-e. Spatial and
temporal bounds are precisely on this rectangle, not on an extension. -/
theorem physicalKS_finiteProtectedHL_barrier_contact (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch : ℝ)
    {a b u v x M K A B : ℝ} (hab : a<b) (ha : 0<a)
    (hM : 0≤M) (hK : 0≤K) (hA : 0<A) (hB : 0≤B)
    (hx : x∈Ioo (u+2*(b-a)*M) (v-2*(b-a)*M))
    (hAmp : ∀ t∈Icc a b,∀ y∈Icc u v,
      |physicalKSGalileanVelocity φ hφ p epoch t y|≤M)
    (hTime : ∀ t∈Icc a b,∀ s∈Icc a b,∀ y∈Icc u v,
      |physicalKSGalileanHeight φ hφ p epoch t y-
        physicalKSGalileanHeight φ hφ p epoch s y|≤K*|t-s|)
    (hbad : physicalKSGalileanHeight φ hφ p epoch b x-
      finiteProtectedHLValue (physicalKSGalileanHeight φ hφ p epoch a) u v (b-a) x+
      4*A*Real.sqrt (b-a)+(A+B)*(b-a)<0) :
    ∃ t∈Ioo a b,∃ y∈Ioo u v,
      (A/Real.sqrt (t-a)+A/Real.sqrt (b-t)+A+B=
        -physicalKSHeightLinearTerm φ hφ t (y+p*(t-epoch))) ∧
      |y-x|≤(b-t)*M := by
  let H := physicalKSGalileanHeight φ hφ p epoch
  have hn : 0≤2*(b-a)*M := by positivity
  have hxI : x∈Icc u v := ⟨by linarith only [hx.1,hn],by linarith only [hx.2,hn]⟩
  have hS (t : ℝ) (ht : t∈Icc a b) (y : ℝ) (hy : y∈Icc u v)
      (z : ℝ) (hz : z∈Icc u v) : |H t y-H t z|≤M*|y-z| := by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w _ => (hasDerivAt_physicalKSGalileanHeight_space φ hφ p epoch t w
        (ha.trans_le ht.1)).hasDerivWithinAt)
      (fun w hw => by simpa only [Real.norm_eq_abs] using hAmp t ht w hw)
      (convex_Icc u v) hz hy
  have hLip := finiteProtectedHLClosedDeficit_lipschitz hab hM hK hxI hS hTime
  have hdist (s : ℝ) (hs : s∈Icc a b) :
      |finiteProtectedHLClosedDeficit H u v a b x s-
        finiteProtectedHLClosedDeficit H u v a b x b|≤(K+M^2/2)*|s-b| := by
    simpa only [Real.dist_eq,NNReal.toReal] using hLip.dist_le_mul s hs b ⟨hab.le,le_rfl⟩
  have hb : finiteProtectedHLClosedDeficit H u v a b x b+
      4*A*Real.sqrt (b-a)+(A+B)*(b-a)<0 := by
    rw [finiteProtectedHLClosedDeficit_terminal]
    exact hbad
  obtain ⟨t,ht,hm⟩ := finiteProtectedHLBarrier_interior_minimum hab hA hB
    (show 0≤K+M^2/2 by positivity) hLip.continuousOn
    (finiteProtectedHLClosedDeficit_initial H u v a b x hab) hdist hb
  obtain ⟨y,hy,hfoot,_hu,hsharp⟩ :=
    (physicalKS_finiteProtectedHL_roots φ hφ p epoch hab ha hM hx hAmp).2.2 t ⟨ht.1.le,ht.2⟩
  have hlocal := finiteProtectedHL_minimum_lifts hM hxI ht hy
    (fun s hs => hS s ⟨hs.1.le,hs.2.le⟩) hfoot hm
  exact ⟨t,ht,y,hy,physicalKS_finiteProtectedHL_parabola_contact φ hφ p epoch
    (finiteProtectedHLValue (H a) u v (b-a) x) b x (ha.trans ht.1) ht.2
    (finiteProtectedHLBarrier_hasDerivAt ht) hlocal,hsharp⟩


end KS.Stability
