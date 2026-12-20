import KS.Stability.Flanks.JumpLive
import KS.Stability.Flanks.JumpPlatformSum
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

def MacroFlankWindowSupply (B₀ B:ℝ) : Prop :=
    ∀ {V h:ℝ},1≤V → 0<h → 1≤h*V →
    let T:=h*V^(1/6000:ℝ);let rad:=h*V*V^(1/12000:ℝ)
    40*h*V≤rad →
    ∀ {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ} {j k:PhysicalFiniteHeightLayer φ hφ} {s t K L R l u:ℝ},
    MacroFlankShortSource j k s t h V (B₀*V^(2-1/1000:ℝ)) K →
    s+2*T=t → T≤l → ∀ lu:l≤u,u≤2*T → ∀ Y:ℝ→ℝ,
    (∀ a∈Icc 0 (2*T),∀ b∈Icc 0 (2*T),|Y a-Y b|≤V*|a-b|) →
    (∀ q∈Icc l u,
      (j.u+(5*h+q)*V<L-V*q ∧ R+V*q<j.v-(5*h+q)*V) ∧
      (L≤Y q-4*rad-2*h*V-V*q ∧ Y q+4*rad+2*h*V+V*q≤R) ∧
      MacroFlankRealWingOscillation j (s+q) (Y q) V h rad) →
    MacroFlankWindowVariance j Y s l u V h T rad B lu

def MacroFlankLiveVariance : Prop :=
    ∃ B₀ B J : ℝ,1≤B₀ ∧ 1≤B ∧ 1≤J ∧ ∀ᶠ V : ℝ in atTop,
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

theorem macro_flank_live_variance_of_windows
    (supply:∀ B₀:ℝ,1≤B₀ → ∃ B:ℝ,1≤B ∧ MacroFlankWindowSupply B₀ B) :
    MacroFlankLiveVariance := by
  obtain ⟨B₀,J,b₀,J1,common⟩:=macro_flank_common_short_source_quantitative
  obtain ⟨B,bp,win⟩:=supply B₀ b₀
  obtain ⟨_,_,sched⟩:=macro_flank_live_receiver_jump
  refine ⟨B₀,B,J,b₀,bp,J1,?_⟩
  filter_upwards [common,sched,macro_flank_short_window_scales,eventually_ge_atTop (1:ℝ)] with V share schedule sizes v1
  intro h T W step φ hφ d α d1 p t ht x hx S j s L R H I₀
  obtain ⟨jshort,K,eqK,closed,src⟩:=share d1 p t ht x hx
  refine ⟨jshort,K,eqK,closed,src,?_⟩
  intro m mp mh ml Y grid c C Cp
  obtain ⟨F,I,l,r,cost,disj,live,cover⟩:=schedule d1 p t ht x hx m mp mh ml Y grid c C Cp
  have vp:=zero_lt_one.trans_le v1
  have hp:0<h:=by dsimp only [h];positivity
  have tp:0<T:=by dsimp only [T];positivity
  obtain ⟨hV,wide⟩:=sizes
  have window (P:{P // P∈F}) (n:ℕ) (hn:n∈I P) :
      ∃ lu:l P n≤r P n,MacroFlankWindowVariance j (Y (P.val.1*(m:ℤ))) s (l P n) (r P n) V h T W B lu := by
    let k:=P.val.1*(m:ℤ)
    obtain ⟨inside,start,lu,stop,real,_⟩:=live P n hn
    exact ⟨lu,win v1 hp hV wide src (show s+2*T=t by dsimp only [s,S];ring) start lu stop
      (Y k) (grid k inside).2.2.1 real⟩
  have platforms:=macro_flank_sum_live_platforms j I (fun P=>Y (P.val.1*(m:ℤ))) l r
    vp tp.le (zero_le_one.trans bp) window cost
  refine ⟨F,I,l,r,cost,disj,
    macro_flank_sum_variance_budget vp tp.le (zero_le_one.trans bp) cost,platforms,?_,cover⟩
  intro P n hn
  obtain ⟨inside,start,_,stop,real,jump⟩:=live P n hn
  exact ⟨inside,start,window P n hn,stop,real,jump⟩

end KS.Stability
