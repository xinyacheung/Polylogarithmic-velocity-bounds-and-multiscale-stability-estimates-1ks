import KS.Stability.SeparatedScales.ForwardPhaseShapeBox
open Set MeasureTheory Metric
namespace KS.Stability.ForwardPhase
open ShotIntegerCertificate RitzModeLedger

theorem joint_frozen_shape_schedule :
    ∃ p∈closedBall centerP (1/10^10:ℝ),shotFull 0 z 0 p=1 ∧ shotFull 0 z 2 p=0 ∧
    ∃ Ct C:ℝ,FrozenReference (profile p) Ct ∧ 0<C ∧ PhysicalShapeBox (profile p) C ∧
      ∀ {ι:Type} (I:Finset ι) {V Z G:ℝ},1≤V →
      let h:=(V^(-(1/3:ℝ)))^4*V^(3/4:ℝ)
      let T:=h*V^(1/6000:ℝ)
      let rad:=h*V*V^(1/12000:ℝ)
      let B:=((3+Z)*C*rankMoment (profile p))^2/4
      let rank:=B*rad*V^(2-2/24000:ℝ)
      ∀ lo hi:ι→ℝ,(I.card:ℝ)*(V^2*rad)≤G*T*V^(3-1/24000:ℝ) → (∀ i∈I,hi i-lo i≤T) →
      (∑ i∈I,∫ _t in lo i..hi i,rank)≤G*B*T*rad*V^(2-1/24000:ℝ):=by
  obtain ⟨p,hp,p0,p2,Ct,F,P⟩:=joint_frozen_physical_rank
  obtain ⟨C,cp,box⟩:=physical_shape_box_at_root P (F.regular.of_le (by decide))
  refine ⟨p,hp,p0,p2,Ct,C,F,cp,box,?_⟩
  intro ι I V Z G v1 h T rad B rank lo hi count len
  have vp:=zero_lt_one.trans_le v1
  apply aggregate_rank I vp (scheduled_rad_power v1).1 _ lo hi count len
  dsimp only [B];positivity
end KS.Stability.ForwardPhase
