import KS.Stability.SeparatedScales.ForwardPhasePhysicalLowerCosts
open Set MeasureTheory Filter Metric
namespace KS.Stability.ForwardPhase
open ShotIntegerCertificate RitzModeLedger

theorem joint_frozen_low_order_schedule :
    ∃ p∈closedBall centerP (1/10^10:ℝ),shotFull 0 z 0 p=1 ∧ shotFull 0 z 2 p=0 ∧
    ∃ Ct C:ℝ,FrozenReference (profile p) Ct ∧ 0<C ∧ PhysicalShapeBox (profile p) C ∧
    ∀ {J δ:ℝ},0≤J → 0<δ → ∃ B:ℝ,0≤B ∧ PhysicalLowOrderCosts (profile p) J δ B ∧
      ∀ {ι:Type} (I:Finset ι) {V G:ℝ},1≤V →
      let h:=(V^(-(1/3:ℝ)))^4*V^(3/4:ℝ)
      let T:=h*V^(1/6000:ℝ)
      let rad:=h*V*V^(1/12000:ℝ)
      ∀ lo hi:ι→ℝ,(I.card:ℝ)*(V^2*rad)≤G*T*V^(3-1/24000:ℝ) → (∀ i∈I,hi i-lo i≤T) →
      (∑ i∈I,∫ _t in lo i..hi i,B*V^(3-2/24000:ℝ))≤G*B*T*V^(3-1/24000:ℝ):=by
  obtain ⟨p,hp,p0,p2,Ct,C,F,cp,box,_⟩:=joint_frozen_shape_schedule
  refine ⟨p,hp,p0,p2,Ct,C,F,cp,box,?_⟩;intro J δ jp dp
  obtain ⟨B,bp,H⟩:=low_order_at_root F jp dp
  refine ⟨B,bp,H,?_⟩;intro ι I V G v1 h T rad lo hi count len
  have vp:=zero_lt_one.trans_le v1
  have hp:0<h:=(scheduled_rad_power v1).1
  have tp:0<T:=by dsimp only [T];positivity
  have n:=(macro_flank_variance_sum I vp hp (B:=0) (by norm_num) (fun _=>0) count (fun _ _=>by simp)).1
  have Q (i:ι) (hi':i∈I):(∫ _t in lo i..hi i,B*V^(3-2/24000:ℝ))≤T*(B*V^(3-2/24000:ℝ)):=by
    rw [intervalIntegral.integral_const,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (len i hi') (by positivity)
  have ex:V^(1/24000:ℝ)*V^(3-2/24000:ℝ)=V^(3-1/24000:ℝ):=by rw [←Real.rpow_add vp];congr 1;norm_num
  calc _≤∑ _i∈I,T*(B*V^(3-2/24000:ℝ)):=Finset.sum_le_sum Q
       _=(I.card:ℝ)*(T*(B*V^(3-2/24000:ℝ))):=by simp
       _≤(G*V^(1/24000:ℝ))*(T*(B*V^(3-2/24000:ℝ))):=mul_le_mul_of_nonneg_right n (by positivity)
       _=_:=by linear_combination G*B*T*ex
end KS.Stability.ForwardPhase
