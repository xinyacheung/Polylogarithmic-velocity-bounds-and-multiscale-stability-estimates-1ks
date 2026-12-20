import KS.Stability.SeparatedScales.ReceiverFundedLives
import KS.Stability.SeparatedScales.ReceiverChosenSchedule
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
local notation "κ₀" => (1/10000000000:ℝ)
local notation "α₀" => (3/10000000000:ℝ)
local notation "c₀" => (7/10000000000:ℝ)
local notation "δ₀" => (2/1000000:ℝ)

set_option maxHeartbeats 1500000 in
theorem separated_scale_receiver_strict_fit {Φ:ℝ→ℝ} {Ct:ℝ} (Fro:RitzModeLedger.FrozenReference Φ Ct)
    {D Γ B C₀:ℝ} (d1:1≤D) (budget:4+κ₀<D*(κ₀/2000)) (gp:1≤Γ) (bp:0≤B) (cp:0≤C₀) :
    ∃ ε:ℝ,0<ε ∧ 4*ε≤1/4 ∧ ∃ stop:ℝ,1≤stop ∧ ∀ {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ} (V₀:ℝ) (n:ℕ),
    let amps:=scaleAmplitude V₀ (κ₀/2000)
    let V:=amps n
    let h:=(V^(-(1/3:ℝ)))^4*V^(3/4:ℝ)
    let T:=h*V^((1/2:ℝ)/3000)
    let W:=4096*Γ*(V*T)
    1≤V₀ → stop≤V → ∀ w:JointWallPhysicalReceiverWindow φ hφ amps n D α₀,w.b-w.a=T →
    ∀ o:ℝ,(∀ t∈Icc w.a w.b,∀ x∈Icc (w.L t) (w.L t+w.D t),|x-(o+(w.history (Fin.last n)).layer.speed*t)|≤3*W) →
    (∀ t∈Ioo w.a w.b,∀ x∈Ioo (w.L t) (w.L t+w.D t),let j:=(w.history (Fin.last n)).layer
      j.age*V^(2-κ₀)/2≤j.bareObservation 0 0 t x) →
    SeparatedFundedLives w Φ Γ C₀ o → MacroMarkedPhysicalFit w Γ B ε := by
  classical
  obtain ⟨ε,ep,em,stop,st,kernel⟩:=separated_scale_receiver_chosen_schedule Fro d1 budget gp bp cp
  refine ⟨ε,ep,em,stop,st,?_⟩
  intro φ hφ V₀ n amps V h T W V1 high w dur o strip deep funded
  unfold MacroMarkedPhysicalFit
  intro V' h' T' W' S s rad step p j H I m Y mp ml mh vel
  have v1:=st.trans high
  have vp:=zero_lt_one.trans_le v1
  have hp:0<h:=by dsimp only [h];positivity
  have hT:h≤T:=by
    have ge:=Real.one_le_rpow v1 (by norm_num : (0:ℝ)≤(1/2)/3000)
    exact le_mul_of_one_le_right hp.le ge
  have rp:0<rad:=by dsimp only [rad,h',V'];positivity
  have Rpos:=Real.rpow_pos_of_pos vp (-1/3+δ₀)
  obtain ⟨F,J,l,r,cost,life,cover⟩:=funded m Y mp ml mh vel rp
  let ix:={P // P∈F}
  let idx:=Finset.univ.sigma J
  let start:=fun e:Σ _P:ix,ℕ =>s+l e.1 e.2
  let finish:=fun e:Σ _P:ix,ℕ =>s+r e.1 e.2
  let path:=fun (e:Σ _P:ix,ℕ) t=>Y (e.1.val.1*(m:ℤ)) (t-s)
  let chart:=fun (P:ix) z=>(⟨Y (P.val.1*(m:ℤ)),s,l P z,r P z,V,rad,rp⟩:MacroFlankGateChart j)
  have stime:w.b∈Icc p.start p.finish:=w.time (Fin.last n) ⟨w.ordered,le_rfl⟩
  have atCenter:|p.center w.b-p.center w.b|≤3*p.width:=by
    rw [sub_self,abs_zero]
    have hb:w.b∈Icc w.a w.b:=⟨w.ordered,le_rfl⟩
    exact (abs_nonneg _).trans (w.space (Fin.last n) w.b hb (w.L w.b) ⟨le_rfl,le_add_of_nonneg_right (w.wide w.b hb).le⟩)
  have rangeT (P:ix) (z:ℕ) (hz:z∈J P):w.a≤s+l P z ∧ s+l P z≤s+r P z ∧ s+r P z≤w.b:=by
    obtain ⟨_,lo,lu,up,_⟩:=life P z hz
    change T≤l P z at lo
    change r P z≤2*T at up
    change w.a≤w.b-2*T+l P z ∧ w.b-2*T+l P z≤w.b-2*T+r P z ∧ w.b-2*T+r P z≤w.b
    constructor <;> (try constructor) <;> linarith only [dur,lo,lu,up]
  have mov (e:Σ _P:ix,ℕ)(he:e∈idx):
      ContinuousOn (path e) (Icc (start e) (finish e)) ∧ ∀ t∈Icc (start e) (finish e),|path e t-path e (start e)|≤V*(t-start e):=by
    obtain ⟨ki,lo,lu,up,_⟩:=life e.1 e.2 (Finset.mem_sigma.mp he).2
    exact separated_scale_receiver_live_translate (hp.le.trans hT) lo lu up (vel _ ki).2.1 (vel _ ki).2.2.1
  have interior (e:Σ _P:ix,ℕ)(he:e∈idx)(t:ℝ)(ht:t∈Ioo (start e) (finish e)):
      (j.u+2*j.age*V≤path e t-4*rad-2*h*V-V*(t-s) ∧ path e t+4*rad+2*h*V+V*(t-s)≤j.v-2*j.age*V) ∧
      MacroFlankRealWingOscillation j t (path e t) V h rad :=by
    have hq:t-s∈Icc (l e.1 e.2) (r e.1 e.2):=by
      change s+l e.1 e.2<t ∧ t<s+r e.1 e.2 at ht
      constructor <;> linarith only [ht.1,ht.2]
    have hh:=(life e.1 e.2 (Finset.mem_sigma.mp he).2).2.2.2.2 (t-s) hq
    refine ⟨hh.1,?_⟩
    have H:MacroFlankRealWingOscillation j (s+(t-s)) (path e t) V h rad:=hh.2
    rwa [show s+(t-s)=t by ring] at H
  have K:=kernel V₀ n V1 high w w.b (p.center w.b) stime atCenter Rpos rp idx w.ordered start finish path
    (fun e he=>rangeT e.1 e.2 (Finset.mem_sigma.mp he).2)
    (fun e he=>⟨by change w.b-T≤s+l e.1 e.2;have k:=(rangeT e.1 e.2 (Finset.mem_sigma.mp he).2).1;linarith only [k,dur],(rangeT e.1 e.2 (Finset.mem_sigma.mp he).2).2.2,(mov e he).1⟩)
    (fun e he=>(mov e he).2) interior
  obtain ⟨ξ,meas,integ,touch,good⟩:=K
  let ξ' :=fun (P:ix) z=>ξ ⟨P,z⟩
  have sel(P:ix)(z:ℕ)(hz:z∈J P):(chart P z).Selected Φ (ξ' P z):=by
    let e:Σ _P:ix,ℕ:=⟨P,z⟩
    have he:e∈idx:=Finset.mem_sigma.mpr ⟨Finset.mem_univ _,hz⟩
    refine ⟨(meas e he).1,(meas e he).2,(integ e he).1,?_⟩
    intro t ht active
    have q:=touch e he t ht active
    have fp:0<(chart P z).floor:=by change 0<V^(1-1/1000000:ℝ)/16;positivity
    have cut:max ((chart P z).floor/4) ((chart P z).A t)=(chart P z).A t:=max_eq_right (by linarith only [active,fp])
    constructor
    · simp only [MacroFlankGateChart.energy,MacroFlankGateChart.objective,cut]
      exact q.1
    · exact q.2
  have charged:=cost ξ' sel
  have charged':(∑ P,∑ z∈J P,∫ t in (s+l P z)..(s+r P z),(chart P z).gated Φ (ξ' P z) t)≤C₀*(w.b-w.a)*V^(3-1/28000:ℝ):=by
    rw [dur];exact charged
  obtain ⟨shape,sm,fee,paid⟩:=good (by simp only [idx,Finset.sum_sigma];exact charged')
  refine ⟨shape,sm,fee,?_⟩
  intro t ht clean Rpos' u du z jet base right R grid χ wt b U slope mat Q col η i hi hot q drift source X
  obtain ⟨i₀,hi₀,modi,_,_,jump,iso,_,near⟩:=source
  have qt:q∈Icc T S:=by
    change T≤t-(w.b-2*T) ∧ t-(w.b-2*T)≤2*T
    constructor <;> linarith only [dur,ht.1,ht.2]
  obtain ⟨P,len,hlen,active,eq,x,hx,hχ,tight,nw⟩:=separated_scale_receiver_live_hit p Y F J l r vp.le hp.le hT rp qt
    (w.time _ ⟨ht.1.le,ht.2.le⟩) (w.space _ t ⟨ht.1.le,ht.2.le⟩) (strip t ⟨ht.1.le,ht.2.le⟩) cover hi₀ modi iso hot near
  let e:Σ _P:ix,ℕ:=⟨P,len⟩
  have he:e∈idx:=Finset.mem_sigma.mpr ⟨Finset.mem_univ _,hlen⟩
  have great:V^(1-1/1000000:ℝ)/16≤physicalTwoFlankHalfJump φ hφ rad rp t (path e t+j.speed*(t-j.epoch)):=by
    change _≤physicalTwoFlankHalfJump φ hφ rad rp t (Y (P.val.1*(m:ℤ)) (t-s)+j.speed*(t-j.epoch))
    rw [eq];exact jump rp
  exact paid t ht clean e he active i _ (strip t ⟨ht.1.le,ht.2.le⟩) ⟨x,hx,hχ,tight,nw⟩ great (deep t ht) jet

end KS.Stability
