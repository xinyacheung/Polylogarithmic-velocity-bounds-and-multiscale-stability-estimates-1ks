import KS.Stability.Flanks.PhysicalGlobalWindows
import KS.Stability.Flanks.ReceiverWindowWings
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- Window selection, total startup cost and physical two-wing oscillation
hold simultaneously for the actual coarse trajectory meeting a real
receiver point. No assumption on wing oscillations enters the selection. -/
theorem macro_flank_scheduled_receiver_protection :
    ∃ B : ℝ,1≤B ∧ ∀ᶠ V : ℝ in atTop,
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
    ∀ (m : ℕ),0<m → (m:ℝ)≤V^(1/24000:ℝ) → V^(1/24000:ℝ)/2≤(m:ℝ) → ∀ (Y : ℤ→ℝ→ℝ),
    (∀ i∈I₀,Y i 0=(i:ℝ)*step ∧ AbsolutelyContinuousOnInterval (Y i) 0 S ∧
      (∀ u∈Icc 0 S,∀ v∈Icc 0 S,|Y i u-Y i v|≤V*|u-v|) ∧ actualFiniteMarkerVelocity H j.u j.v h S (Y i)) →
    ∀ c C : ℝ,0≤C →
    ∃ (F : Finset (ℤ×ℤ)) (I : {p // p∈F}→Finset ℕ) (l r : {p // p∈F}→ℕ→ℝ),
    ((∑ p,(I p).card):ℝ)*(V^2*W)≤12*(1+4*(C+9))*T*V^(3-1/24000:ℝ) ∧
    (∀ p,∀ i∈I p,∀ j∈I p,i<j → r p i≤l p j) ∧
    ∀ q∈Icc T S,∀ i∈I₀,i%(m:ℤ)=0 → |Y i q-c|≤C*(V*T) →
    (∀ k∈I₀,k%(m:ℤ)=0 → Y k q=Y i q ∨ 4*W≤|Y k q-Y i q|) →
    ∀ g,s+q∈Icc p.start p.finish → |g-p.center (s+q)|≤3*p.width →
    |Y i q-(g-j.speed*(s+q-j.epoch))|≤h*V →
    ∃ (P : {P // P∈F}) (n : ℕ),n∈I P ∧ q∈Icc (l P n) (r P n) ∧
      let k:=P.val.1*(m:ℤ)
      k∈I₀ ∧ Y k q=Y i q ∧ T≤l P n ∧ r P n≤S ∧
      ∀ u∈Icc (l P n) (r P n),
        (j.u+(5*h+u)*V<L-V*u ∧ U+V*u<j.v-(5*h+u)*V) ∧
        (L≤Y k u-4*W-2*h*V-V*u ∧ Y k u+4*W+2*h*V+V*u≤U) ∧
        MacroFlankRealWingOscillation j (s+u) (Y k u) V h W := by
  obtain ⟨B,hB,windows⟩:=macro_flank_physical_global_windows
  refine ⟨B,hB,?_⟩
  filter_upwards [windows,macro_flank_receiver_window_wings,separated_scale_receiver_powers] with V cover wing powers
  have eqT : (1/2:ℝ)/3000=1/6000:=by norm_num
  simp only [eqT] at powers
  intro h T W step φ hφ d α d1 p t ht x hx S j s L U H I₀ m mp mh ml Y grid c C Cp
  obtain ⟨V1,hp,_,tp,ts,_⟩:=powers
  change 0<h at hp
  change 0<T at tp
  change T≤1/16 at ts
  have vp:=zero_lt_one.trans_le V1
  have htT : h≤T:=by
    exact le_mul_of_one_le_right hp.le (Real.one_le_rpow V1 (by norm_num))
  have width : W≤V*T:=by
    have d:=Real.rpow_le_rpow_of_exponent_le V1 (by norm_num : (1/12000:ℝ)≤1/6000)
    dsimp only [W,T];nlinarith only [mul_le_mul_of_nonneg_left d (mul_pos hp vp).le]
  obtain ⟨F,I,l,r,cost,disj,all⟩:=cover d1 p t ht x hx m ml Y grid c C Cp
  refine ⟨F,I,l,r,cost,disj,?_⟩
  intro q hq i ii div core iso g time space close
  obtain ⟨P,n,hn,now,inside,md,center,start,stop,gaps⟩:=all q hq i ii div core iso
  let k:=P.val.1*(m:ℤ)
  have qall : q∈Icc 0 (2*T):=⟨tp.le.trans hq.1,hq.2⟩
  have marg:=macro_flank_window_interior V1 d1 tp ts htT width p time space qall (Y k)
    (fun u hu=>(grid k inside).2.2.1 u hu q qall) (by simpa only [k,center] using close)
  refine ⟨P,n,hn,now,inside,center,start,stop,?_⟩
  intro u hu
  have age : u∈Icc T S:=⟨start.trans hu.1,hu.2.trans stop⟩
  obtain ⟨left,right⟩:=marg u ⟨tp.le.trans age.1,age.2⟩
  have A1 : 1≤j.age:=by change 1≤p.layer.age;rw [p.age];exact Real.one_le_rpow V1 (zero_le_one.trans d1)
  have size:=mul_lt_mul_of_pos_right (show 5*h+2*u<2*j.age by
    have cap : u≤2*T:=age.2
    linarith only [cap,htT,ts,A1]) vp
  refine ⟨⟨by dsimp only [L];linarith only [size],by dsimp only [U];linarith only [size]⟩,⟨left,right⟩,?_⟩
  exact wing d1 p t ht x hx m mp mh Y grid u age k inside md left right (gaps u hu)

theorem macro_flank_scheduled_receiver_wings :
    ∃ B : ℝ,1≤B ∧ ∀ᶠ V : ℝ in atTop,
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
    ∀ (m : ℕ),0<m → (m:ℝ)≤V^(1/24000:ℝ) → V^(1/24000:ℝ)/2≤(m:ℝ) → ∀ (Y : ℤ→ℝ→ℝ),
    (∀ i∈I₀,Y i 0=(i:ℝ)*step ∧ AbsolutelyContinuousOnInterval (Y i) 0 S ∧
      (∀ u∈Icc 0 S,∀ v∈Icc 0 S,|Y i u-Y i v|≤V*|u-v|) ∧ actualFiniteMarkerVelocity H j.u j.v h S (Y i)) →
    ∀ c C : ℝ,0≤C →
    ∃ (F : Finset (ℤ×ℤ)) (I : {p // p∈F}→Finset ℕ) (l r : {p // p∈F}→ℕ→ℝ),
    ((∑ p,(I p).card):ℝ)*(V^2*W)≤12*(1+4*(C+9))*T*V^(3-1/24000:ℝ) ∧
    (∀ p,∀ i∈I p,∀ j∈I p,i<j → r p i≤l p j) ∧
    ∀ q∈Icc T S,∀ i∈I₀,i%(m:ℤ)=0 → |Y i q-c|≤C*(V*T) →
    (∀ k∈I₀,k%(m:ℤ)=0 → Y k q=Y i q ∨ 4*W≤|Y k q-Y i q|) →
    ∀ g,s+q∈Icc p.start p.finish → |g-p.center (s+q)|≤3*p.width →
    |Y i q-(g-j.speed*(s+q-j.epoch))|≤h*V →
    ∃ (P : {P // P∈F}) (n : ℕ),n∈I P ∧ q∈Icc (l P n) (r P n) ∧
      let k:=P.val.1*(m:ℤ)
      k∈I₀ ∧ Y k q=Y i q ∧ T≤l P n ∧ r P n≤S ∧
      ∀ u∈Icc (l P n) (r P n),MacroFlankRealWingOscillation j (s+u) (Y k u) V h W := by
  obtain ⟨B,hB,src⟩:=macro_flank_scheduled_receiver_protection
  refine ⟨B,hB,?_⟩
  filter_upwards [src] with V paid
  intro h T W step φ hφ d α d1 p t ht x hx S j s L U H I₀ m mp mh ml Y grid c C Cp
  obtain ⟨F,I,l,r,cost,disj,all⟩:=paid d1 p t ht x hx m mp mh ml Y grid c C Cp
  refine ⟨F,I,l,r,cost,disj,?_⟩
  intro q hq i ii div core iso g time space close
  obtain ⟨P,n,hn,now,inside,center,start,stop,real⟩:=all q hq i ii div core iso g time space close
  exact ⟨P,n,hn,now,inside,center,start,stop,fun u hu=>(real u hu).2.2⟩
end KS.Stability
