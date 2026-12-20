import KS.Stability.FiniteIntervals.ProtectedHLContactLift
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology
namespace KS.Stability
theorem finite_HL_rectangle_contact {H : ℝ → ℝ → ℝ} {I : ℝ → ℝ}
    {u v a b x M t y : ℝ} (hM : 0≤M) (hx : x∈Icc u v)
    (ht : t∈Ioo a b) (_hy : y∈Ioo u v)
    (hS : ∀ s∈Ioo a b,∀ z∈Icc u v,∀ w∈Icc u v,|H s z-H s w|≤M*|z-w|)
    (hfoot : finiteProtectedHLValue (H t) u v (b-t) x=
      shallowForesightAction (H t) (b-t) x y)
    (hm : IsMinOn (fun s => finiteProtectedHLClosedDeficit H u v a b x s+I s)
      (Icc a b) t) :
    IsMinOn (fun z : ℝ × ℝ => H z.1 z.2-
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

theorem finite_HL_bad_deficit_contact {H : ℝ → ℝ → ℝ} {a b u v x M K A B : ℝ}
    (hab : a<b) (hM : 0≤M) (hK : 0≤K) (hA : 0<A) (hB : 0≤B)
    (hx : x∈Ioo (u+2*(b-a)*M) (v-2*(b-a)*M))
    (hS : ∀ t∈Icc a b,∀ z∈Icc u v,∀ y∈Icc u v,|H t z-H t y|≤M*|z-y|)
    (hT : ∀ t∈Icc a b,∀ s∈Icc a b,∀ y∈Icc u v,|H t y-H s y|≤K*|t-s|)
    (bad : H b x-finiteProtectedHLValue (H a) u v (b-a) x+
      4*A*Real.sqrt (b-a)+(A+B)*(b-a)<0) :
    let ψ := finiteProtectedHLParabola (finiteProtectedHLValue (H a) u v (b-a) x)
      b x (finiteProtectedHLBarrier a b A B)
    ∃ t∈Ioo a b,∃ y∈Ioo u v, |y-x|≤2*(b-t)*M ∧
      IsMinOn (fun z : ℝ × ℝ => H z.1 z.2-ψ z.1 z.2) (Ioo a b ×ˢ Icc u v) (t,y) := by
  intro ψ
  have hn : 0≤2*(b-a)*M := by positivity
  have hxI : x∈Icc u v := ⟨by linarith only [hx.1,hn],by linarith only [hx.2,hn]⟩
  have lip := finiteProtectedHLClosedDeficit_lipschitz hab hM hK hxI hS hT
  have dist (s) (hs : s∈Icc a b) :
      |finiteProtectedHLClosedDeficit H u v a b x s-
        finiteProtectedHLClosedDeficit H u v a b x b|≤(K+M^2/2)*|s-b| := by
    simpa only [Real.dist_eq,NNReal.toReal] using lip.dist_le_mul s hs b ⟨hab.le,le_rfl⟩
  rw [←finiteProtectedHLClosedDeficit_terminal] at bad
  obtain ⟨t,ht,hm⟩ := finiteProtectedHLBarrier_interior_minimum hab hA hB
    (show 0≤K+M^2/2 by positivity) lip.continuousOn
    (finiteProtectedHLClosedDeficit_initial H u v a b x hab) dist bad
  obtain ⟨y,hy,minim,eq,reach⟩ := finiteProtectedHLValue_attained
    (sub_pos.mpr ht.2) hM hxI (hS t ⟨ht.1.le,ht.2.le⟩)
  have bound := reach y hy ((minim x hxI).trans_eq (by simp [shallowForesightAction]))
  have grow := mul_le_mul_of_nonneg_right (show 2*(b-t)≤2*(b-a) by linarith only [ht.1]) hM
  have interior : y∈Ioo u v := ⟨by linarith only [(abs_le.mp bound).1,hx.1,grow],
    by linarith only [(abs_le.mp bound).2,hx.2,grow]⟩
  exact ⟨t,ht,y,interior,bound,finite_HL_rectangle_contact hM hxI ht interior
    (fun s hs => hS s ⟨hs.1.le,hs.2.le⟩) eq hm⟩
end KS.Stability
