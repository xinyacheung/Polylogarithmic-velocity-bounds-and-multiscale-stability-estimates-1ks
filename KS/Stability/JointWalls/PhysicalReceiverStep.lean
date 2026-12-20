import KS.Stability.JointWalls.CompletePhysicalFamily
import KS.Stability.JointWalls.ProtectedMotherStep
import KS.Stability.JointWalls.ShallowReceiverCriterion
import KS.Stability.JointWalls.DeepChildCriterion
import KS.Stability.JointWalls.ReceiverRateRecursion
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
set_option maxHeartbeats 2400000 in
/-- Uniform complete-window recurrence on the true evolving receivers.
The deep term is restricted to fully observed clamped domains. Every
shallow term is constructed from smaller actual receivers. -/
theorem joint_wall_physical_receiver_step {κ d α : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤d) (budget : 4+κ<d*(κ/2000)) (hα : 0<α) (hs : 2*κ<α) (he : 0<4/3-α-2*κ) :
    ∃ ct K rough m : ℝ,0<ct ∧ 0≤K ∧ 0≤rough ∧ 1<m ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (V₀ : ℝ) (i : ℕ) (rate : ℝ),
    let A:=scaleAmplitude V₀ (κ/2000)
    let H:=fun j=>ct*(A j)^(d-κ)
    1≤V₀ → m≤A i → m≤A (i+1) → 0≤rate →
    JointWallDeepReceiverRate (φ:=φ) (hφ:=hφ) A i d α κ (H i) rate →
    JointWallReceiverRate (φ:=φ) (hφ:=hφ) A (i+1) d α (H (i+1)) rate →
    ∀ w : JointWallPhysicalReceiverWindow φ hφ A i d α,w.b-w.a=H i →
      ∀ G : JointWallPhysicalReceiverGrid w,‖G.flow‖≤Real.exp (rate*H i+Real.log (9+432*192*K)+
        (A (i+1))^(d+4/3-α)/4+rough*(A i)^(4/3:ℝ)*H (i+1)) := by
  obtain ⟨γ,m₀,K,γ0,m1,K0,pay⟩:=joint_wall_protected_mother_step hk hk₁ D1 budget hα hs he
  obtain ⟨γ',m',γ0',m1',shallow⟩:=joint_wall_shallow_receiver_criterion hk hk₁ D1 budget hα
  let Γ:=max γ γ'
  have Γ0:=γ0.trans (le_max_left γ γ')
  obtain ⟨ct,cx,m₂,tp,xp,m₂1,make⟩:=joint_wall_complete_physical_family (α:=α) hk hk₁ D1 budget Γ Γ0
  let m:=max m₀ (max m' m₂)
  let rough:=Γ*(2:ℝ)^(4/3:ℝ)/2
  have rough0 : 0≤rough:=by dsimp only [rough];positivity
  refine ⟨ct,K,rough,m,tp,K0,rough0,m1.trans_le (le_max_left ..),?_⟩
  intro φ hφ V₀ i rate A H V1 high yhigh rate0 deep ih w dur G
  let V:=A i
  let v:=A (i+1)
  let p:=w.history (Fin.last i)
  let W:=cx*p.layer.age*V^(1-κ)
  let ℓ:=W/4
  let k:=(2*V)^(1/3:ℝ)
  let vm:=p.layer.speed
  have v1 : 1≤v:=m1.le.trans ((le_max_left ..).trans yhigh)
  have Vpos:=zero_lt_one.trans (m1.trans_le ((le_max_left ..).trans high))
  have vv : v=V^(1-κ/2000):=scaleAmplitude_succ V₀ (κ/2000) i V1
  have small : v≤V:=by
    rw [vv]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (show 1≤V from m1.le.trans ((le_max_left ..).trans high))
      (show 1-κ/2000≤1 by linarith only [hk])
  have Wpos : 0<W:=mul_pos (mul_pos xp p.layer.hAge) (Real.rpow_pos_of_pos Vpos _)
  have ell : 0<ℓ:=div_pos Wpos (by norm_num)
  have hpos : 0<H (i+1):=mul_pos tp (Real.rpow_pos_of_pos (zero_lt_one.trans_le v1) _)
  obtain ⟨mcount,n,z,I,u,L,D,t,T,cut,der,U,eqn,l0,d0,t0,t1,ord,c0,co,lens,rem,clock,wide,hull,chart,k1,cube,far,near,branches,lookup⟩:=
    make w G 0 (H (i+1)) ((le_max_right m' m₂).trans ((le_max_right ..).trans high)) dur hpos
  let kc:=(2*v)^(1/3:ℝ)
  have kc1 : 1≤kc:=Real.one_le_rpow (by linarith only [v1]) (by norm_num)
  have cc : kc^3=2*v:=by
    dsimp only [kc]
    rw [←Real.rpow_natCast,←Real.rpow_mul (by linarith only [v1] : 0≤2*v)]
    norm_num
  have factor : Γ*(2*V)^(4/3:ℝ)/2=rough*V^(4/3:ℝ):=by
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) Vpos.le];dsimp only [rough];ring
  have raw:=pay t T der U L D 0 V₀ i w.history 0 ℓ k W 192 Γ ct rate rough
    V1 ((le_max_left ..).trans high) k1 cube (le_max_left ..) (le_refl _) tp rate0 rough0 ell ord
    (t0.symm ▸ w.start) clock (fun c r=>(chart c r).2.2)
    (by rw [t0,t1];exact wide) (fun r=>⟨(chart 0 r).1,(chart 0 r).2.1⟩)
    (by rw [t0,t1];exact w.time) (by rw [t0,t1,l0,d0];exact w.space)
    (by rw [t0,t1];exact far)
  dsimp only at raw
  rw [t0,t1] at raw
  have feed : _ := raw (by
    intro b hb e e0 touch
    rw [l0,d0] at hb e0
    obtain ⟨c,ci,unique⟩:=lookup b hb e e0 touch
    subst b
    obtain ⟨off,chosen,Q,idx,speed,width⟩:=branches c
    refine ⟨Q,width.ge,by simpa only [speed] using off,by simpa only [width] using near,?_⟩
    have ch:=joint_wall_chosen_pair_alternative p L D 0 w.a w.b 0 ℓ k κ (I c) Q (by
      rw [speed,width];exact chosen)
    rcases ch with ⟨_,paid⟩|⟨child,drift,epoch,st,en,Cw,Cc⟩
    · exact Or.inl (joint_wall_deep_child_criterion w L D 0 0 vm ℓ k κ rate (H i) (I c) Q
        t T der (U Q.child) l0 d0 (hull _) (wide _) t0 t1 ord clock (chart _) dur paid deep)
    · apply Or.inr
      have childData : ∃ c' : HLProtectedReceiver φ hφ v d α,c'.start=w.a ∧ c'.finish=w.b ∧
          c'.width=Q.W ∧ c'.center=(fun s=>(0:ℝ)+(I c:ℝ)*ℓ+ℓ/2+vm*w.b+Q.u*(s-w.b)):=by
        rw [vv];exact ⟨child,st,en,Cw,Cc⟩
      obtain ⟨cur,a₀,b₀,wd,cen⟩:=childData
      have payC:=shallow V₀ w L D 0 0 vm ℓ k (I c) Q cur t T der (U Q.child) cut (H (i+1)) rate 192 Γ kc V
        l0 d0 (hull _) (wide _) (by rw [a₀,b₀]) cen wd t0 t1 ord clock (chart _) c0 co lens rem.le
        V1 ((le_max_left m' m₂).trans ((le_max_right ..).trans yhigh)) small kc1 cc (le_refl _) (le_max_right ..) ih
      rw [factor] at payC
      change JointWallChildSlices (φ:=φ) (hφ:=hφ) (fun r=>(U Q.child r).S) t
        (jointWallPhysicalAncestor (fun j=>(w.history j).layer)) (L Q.child) (D Q.child) v α d rate
        (rough*V^(4/3:ℝ)) (ct*v^(d-κ)) at payC
      rw [vv] at payC
      exact payC)
  rw [l0,d0] at feed
  rw [eqn]
  refine feed.trans (Real.exp_le_exp.mpr ?_)
  have exp1:=Real.exp_le_one_iff.mpr (show -(k*W)/16≤0 by nlinarith only [mul_nonneg (zero_le_one.trans k1) Wpos.le])
  have tail:=mul_le_mul_of_nonneg_left exp1 (show 0≤432*192*K by positivity)
  have log:=Real.log_le_log (show 0<9+432*192*K*Real.exp (-(k*W)/16) by positivity)
    (show 9+432*192*K*Real.exp (-(k*W)/16)≤9+432*192*K by linarith only [tail])
  rw [dur,←vv]
  dsimp only [H,v]
  linarith only [log]
end KS.Stability