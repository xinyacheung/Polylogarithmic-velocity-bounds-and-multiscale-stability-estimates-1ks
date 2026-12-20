import KS.Stability.Flanks.ScheduledReceiverWings
import KS.Stability.Flanks.JumpRegistered
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- The signed jump is Lipschitz on each retained window in both time coordinates. The energy
and sampled variance may therefore be summed over the entire returned
family, including windows chosen for different triggering times. -/
theorem macro_flank_live_receiver_jump :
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
    (∀ P,∀ n∈I P,let k:=P.val.1*(m:ℤ)
      k∈I₀ ∧ T≤l P n ∧ l P n≤r P n ∧ r P n≤S ∧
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
      Y (P.val.1*(m:ℤ)) q=Y i q := by
  classical
  obtain ⟨B,hB,src⟩:=macro_flank_scheduled_receiver_protection
  refine ⟨B,hB,?_⟩
  filter_upwards [src,macro_flank_scheduled_jump_scales,separated_scale_receiver_powers] with V paid rs pow
  have eqT : (1/2:ℝ)/3000=1/6000:=by norm_num
  simp only [eqT] at pow
  intro h T W step φ hφ d α d1 p t ht x hx S j s L U H I₀ m mp mh ml Y grid c C Cp
  obtain ⟨F,I,l,r,cost,disj,all⟩:=paid d1 p t ht x hx m mp mh ml Y grid c C Cp
  let valid:=fun (P : {p // p∈F}) (n : ℕ)=>
    let k:=P.val.1*(m:ℤ)
    k∈I₀ ∧ T≤l P n ∧ l P n≤r P n ∧ r P n≤S ∧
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
      LipschitzOnWith K Aabs (Icc (s+l P n) (s+r P n))
  let live:=fun P=>(I P).filter (valid P)
  obtain ⟨V1,_,_,tp,ts,_⟩:=pow
  change 0<T at tp
  change T≤1/16 at ts
  obtain ⟨large,upper⟩:=rs
  change 1≤W at large
  change W≤V*T at upper
  have vp:=zero_lt_one.trans_le V1
  have hp : 0<h:=by dsimp only [h];positivity
  have wp : 0<W:=by dsimp only [W];positivity
  have count : (∑ P,(live P).card)≤∑ P,(I P).card:=Finset.sum_le_sum (fun P _=>Finset.card_filter_le ..)
  refine ⟨F,live,l,r,?_,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast count) (show 0≤V^2*W by positivity)).trans cost
  · intro P n hn j hj order
    exact disj P n (Finset.mem_filter.mp hn).1 j (Finset.mem_filter.mp hj).1 order
  · intro P n hn
    exact (Finset.mem_filter.mp hn).2
  intro q hq i ii div core iso g time space close
  obtain ⟨P,n,hn,now,inside,center,start,stop,real⟩:=all q hq i ii div core iso g time space close
  let k:=P.val.1*(m:ℤ)
  have link:|Y k q-(g-j.speed*(s+q-j.epoch))|≤h*V:=by rw [show Y k q=Y i q from center];exact close
  have htime:h≤T:=le_mul_of_one_le_right hp.le (Real.one_le_rpow V1 (by norm_num))
  have J:=macro_flank_registered_half_jump V1 d1 tp ts hp htime upper large p ht hx q hq g time space
    (Y k) (grid k inside).2.2.1 link (l P n) (r P n) start (now.1.trans now.2) stop
  refine ⟨P,n,Finset.mem_filter.mpr ⟨hn,inside,start,now.1.trans now.2,stop,real,?_⟩,now,center⟩
  intro rp A Aabs K
  refine ⟨J.1,J.2.1,J.2.2,?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro τ hτ υ hυ
  have times {t:ℝ} (ht:t∈Icc (s+l P n) (s+r P n)):t-s∈Icc (l P n) (r P n):=
    ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have rel:=J.1.dist_le_mul (τ-s) (times hτ) (υ-s) (times hυ)
  change |A (τ-s)-A (υ-s)|≤(K:ℝ)*|(τ-s)-(υ-s)| at rel
  change |Aabs τ-Aabs υ|≤(K:ℝ)*|τ-υ|
  simpa only [A,Aabs,add_sub_cancel,sub_sub_sub_cancel_right] using rel
end KS.Stability
