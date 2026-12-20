import KS.Stability.Flanks.JumpGateWindow
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

theorem macro_flank_sum_live_gate {ι:Type*} [Fintype ι] (I:ι→Finset ℕ)
    {V h B H G:ℝ} (vp:0<V) (hp:0<h) (bp:0≤B) (Hp:0≤H) (val:ι→ℕ→ℝ) :
    let T:=h*V^(1/6000:ℝ);let rad:=h*V*V^(1/12000:ℝ)
    ((∑ i,(I i).card):ℝ)*(V^2*rad)≤G*T*V^(3-1/24000:ℝ) →
    (∀ i,∀ n∈I i,val i n≤T*B*(h*V)*V^2+(2+12*macroFlankKernelCap)*(2*(H*T*rad*V^(2-2/24000:ℝ)))) →
    (∑ i,∑ n∈I i,val i n)≤G*(B+(2+12*macroFlankKernelCap)*(2*H))*T*rad*V^(2-1/24000:ℝ) := by
  classical
  intro T rad count each
  let S:=Finset.univ.sigma I
  let J:=fun x:Σ _i:ι,ℕ=>val x.1 x.2
  let Q:=fun _x:Σ _i:ι,ℕ=>2*(H*T*rad*V^(2-2/24000:ℝ))
  have D:=macroFlankKernelCap_nonneg
  have P:=macro_flank_gate_reference_sum S (B:=B) (P:=2+12*macroFlankKernelCap) (H:=2*H) (G:=G)
    vp hp bp (by positivity) (by positivity) Q J (by simpa only [S,Finset.card_sigma,Nat.cast_sum] using count)
    (by intro i hi;dsimp only [Q];apply le_of_eq;ring)
    (fun i hi=>each _ _ (Finset.mem_sigma.mp hi).2)
  simpa only [S,Finset.sum_sigma,J] using P


def MacroFlankLiveGateFamily (Φ:ℝ→ℝ) : Prop :=
    ∃ B₀ B J Bg : ℝ,1≤B₀ ∧ 1≤B ∧ 1≤J ∧ 1≤Bg ∧ ∀ᶠ V : ℝ in atTop,
    let h:=(V^(-(1/3:ℝ)))^4*V^(3/4:ℝ)
    let T:=h*V^(1/6000:ℝ)
    let W:=h*V*V^(1/12000:ℝ)
    let step:=T*V^(1-1/12000:ℝ)
    ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {d α : ℝ},1≤d →
    ∀ p : HLProtectedReceiver φ hφ V d α,∀ t∈Icc p.start p.finish,∀ x,|x-p.center t|≤3*p.width →
    let S:=2*T
    let j:=p.layer
    let s:=t-S
    let L:=j.u+2*j.age*V
    let U:=j.v-2*j.age*V
    let H:=fun q=>physicalKSGalileanHeight φ hφ j.speed j.epoch (s+q)
    let I₀:=Finset.Icc ⌈L/step⌉ ⌊U/step⌋
    ∃ (jshort:PhysicalFiniteHeightLayer φ hφ) (K:ℝ),K=J*V^(4/3:ℝ) ∧ MacroFlankClosedSlope jshort K ∧
    MacroFlankShortSource j jshort s t h V (B₀*V^(2-1/1000:ℝ)) K ∧
    ∀ (m : ℕ),0<m → (m:ℝ)≤V^(1/24000:ℝ) → V^(1/24000:ℝ)/2≤(m:ℝ) → ∀ (Y : ℤ→ℝ→ℝ),
    (∀ i∈I₀,Y i 0=(i:ℝ)*step ∧ AbsolutelyContinuousOnInterval (Y i) 0 S ∧
      (∀ u∈Icc 0 S,∀ v∈Icc 0 S,|Y i u-Y i v|≤V*|u-v|) ∧ actualFiniteMarkerVelocity H j.u j.v h S (Y i)) →
    ∀ c C : ℝ,0≤C →
    ∃ (F : Finset (ℤ×ℤ)) (I : {p // p∈F}→Finset ℕ) (l r : {p // p∈F}→ℕ→ℝ),
    ((∑ p,(I p).card):ℝ)*(V^2*W)≤12*(1+4*(C+9))*T*V^(3-1/24000:ℝ) ∧
    (∀ p,∀ i∈I p,∀ j∈I p,i<j → r p i≤l p j) ∧
    (2*((∑ P,(I P).card):ℝ)*(B*T*W*V^(2-2/24000:ℝ))≤24*(1+4*(C+9))*B*T^2*V^(3-3/24000:ℝ)) ∧
    (∃ mside:{P // P∈F}→ℕ→Bool→ℝ→ℝ,
      (∀ P,∀ n∈I P,∀ side:Bool,let k:=P.val.1*(m:ℤ)
        let sign:ℝ:=if side then 1 else -1
        MacroFlankPlatform j (Y k) (mside P n side) s (l P n) (r P n) h W sign ∧
        MacroFlankPlatformRegular j (Y k) (mside P n side) s (l P n) (r P n) V h W sign ∧
        macroFlankVarianceIntegral j (Y k) (mside P n side) s (l P n) (r P n) V h W sign≤B*T*W*V^(2-2/24000:ℝ)) ∧
      (∀ P,∀ n∈I P,MacroFlankGateComparison j Φ (Y (P.val.1*(m:ℤ))) (mside P n false) (mside P n true)
        s (l P n) (r P n) V h T W Bg B) ∧
      (∑ P,∑ n∈I P,∫ τ in (s+l P n)..(s+r P n),
        macroFlankGateMajorant j (Y (P.val.1*(m:ℤ))) (mside P n false) (mside P n true) s V h W Bg τ)
          ≤(12*(1+4*(C+9)))*(Bg+(2+12*macroFlankKernelCap)*(2*B))*T*W*V^(2-1/24000:ℝ) ∧
      (∑ P,∑ n∈I P,
        (macroFlankVarianceIntegral j (Y (P.val.1*(m:ℤ))) (mside P n true) s (l P n) (r P n) V h W 1+
         macroFlankVarianceIntegral j (Y (P.val.1*(m:ℤ))) (mside P n false) s (l P n) (r P n) V h W (-1)))
        ≤24*(1+4*(C+9))*B*T^2*V^(3-3/24000:ℝ)) ∧
    (∀ P,∀ n∈I P,let k:=P.val.1*(m:ℤ)
      k∈I₀ ∧ T≤l P n ∧ (∃ lu:l P n≤r P n,MacroFlankWindowVariance j (Y k) s (l P n) (r P n) V h T W B lu) ∧ r P n≤S ∧
      (∀ u∈Icc (l P n) (r P n),
        (j.u+(5*h+u)*V<L-V*u ∧ U+V*u<j.v-(5*h+u)*V) ∧
        (L≤Y k u-4*W-2*h*V-V*u ∧ Y k u+4*W+2*h*V+V*u≤U) ∧
        MacroFlankRealWingOscillation j (s+u) (Y k u) V h W) ∧
      ∀ rp:0<W,
      let A:=fun a=>physicalTwoFlankHalfJump φ hφ W rp (s+a) (Y k a+j.speed*(s+a-j.epoch))
      let Aabs:=fun τ=>physicalTwoFlankHalfJump φ hφ W rp τ (Y k (τ-s)+j.speed*(τ-j.epoch))
      let K:NNReal:=⟨macroFlankJumpConstant*V^2/W,div_nonneg (mul_nonneg macroFlankJumpConstant_nonneg (sq_nonneg _)) rp.le⟩
      LipschitzOnWith K A (Icc (l P n) (r P n)) ∧ AbsolutelyContinuousOnInterval A (l P n) (r P n) ∧
      (∀ᵐ a:ℝ,a∈Icc (l P n) (r P n) → |deriv A a|≤K) ∧
      LipschitzOnWith K Aabs (Icc (s+l P n) (s+r P n))) ∧
    ∀ q∈Icc T S,∀ i∈I₀,i%(m:ℤ)=0 → |Y i q-c|≤C*(V*T) →
    (∀ k∈I₀,k%(m:ℤ)=0 → Y k q=Y i q ∨ 4*W≤|Y k q-Y i q|) →
    ∀ g,s+q∈Icc p.start p.finish → |g-p.center (s+q)|≤3*p.width →
    |Y i q-(g-j.speed*(s+q-j.epoch))|≤h*V →
    ∃ (P : {P // P∈F}) (n : ℕ),n∈I P ∧ q∈Icc (l P n) (r P n) ∧
      Y (P.val.1*(m:ℤ)) q=Y i q

theorem macro_flank_live_gate_family (Φ:ℝ→ℝ) {Z:ℝ} (zp:0≤Z) (cf:Continuous Φ)
    (wave:∀ y,|Φ y|≤Z) (dint:Integrable (fun y=>|Φ y-(if y≤0 then 1 else -1)|)) :
    MacroFlankLiveGateFamily Φ := by
  obtain ⟨B₀,B,J,b₀,bp,jp,supply⟩:=macro_flank_live_receiver_variance
  obtain ⟨Bg,gb,gate⟩:=macro_flank_gate_short_window Φ zp cf wave dint
  refine ⟨B₀,B,J,Bg,b₀,bp,jp,gb,?_⟩
  filter_upwards [supply,macro_flank_short_window_scales,eventually_ge_atTop (1:ℝ)] with V share sizes v1
  intro h T W step φ hφ d α d1 p t ht x hx S j s L R HH I₀
  obtain ⟨k,K,eqK,closed,src,all⟩:=share d1 p t ht x hx
  refine ⟨k,K,eqK,closed,src,?_⟩
  intro m mp mh ml Y grid c C Cp
  obtain ⟨F,I,l,r,cost,disj,pay,⟨mside,plat,sum⟩,live,cover⟩:=all m mp mh ml Y grid c C Cp
  have vp:=zero_lt_one.trans_le v1
  have hp:0<h:=by dsimp only [h];positivity
  have tp:0<T:=by dsimp only [T];positivity
  obtain ⟨hV,wide⟩:=sizes
  let YP:=fun (P:{P // P∈F})=>Y (P.val.1*(m:ℤ))
  have per (P:{P // P∈F}) (n:ℕ) (hn:n∈I P):
      MacroFlankGateComparison j Φ (YP P) (mside P n false) (mside P n true) s (l P n) (r P n) V h T W Bg B:=by
    obtain ⟨_,start,⟨lu,_⟩,stop,real,_⟩:=live P n hn
    exact gate _ _ _ src (show s+2*T=t by dsimp only [s,S];ring) hp v1 tp hV wide start lu stop
      (fun q hq=>⟨(real q hq).1,(real q hq).2.1⟩) (by intro side;cases side <;> exact (plat P n hn _).2)
  let val:=fun (P:{P // P∈F}) (n:ℕ)=>∫ τ in (s+l P n)..(s+r P n),
      macroFlankGateMajorant j (YP P) (mside P n false) (mside P n true) s V h W Bg τ
  have total:=macro_flank_sum_live_gate I (B:=Bg) (H:=B) vp hp (zero_le_one.trans gb) (zero_le_one.trans bp) val cost
    (fun P n hn=>(per P n hn).2.2.1)
  exact ⟨F,I,l,r,cost,disj,pay,⟨mside,plat,per,total,sum⟩,live,cover⟩

end KS.Stability
