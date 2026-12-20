import KS.Stability.Flanks.JumpChartClock
import KS.Stability.Flanks.JumpChartSelection
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

def MacroFlankLiveCurvatureClock (Φ:ℝ→ℝ) : Prop :=
    ∃ B₀ B J Bg : ℝ,1≤B₀ ∧ 1≤B ∧ 1≤J ∧ 1≤Bg ∧
    ∀ {C f g ν clock:ℝ},0≤C → 0≤f → 0≤g → 0<ν → 0≤clock → ∀ᶠ V : ℝ in atTop,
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
    ∀ c : ℝ,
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
      (∀ rp:0<W,let w:=fun (P:{P // P∈F}) n=>(⟨Y (P.val.1*(m:ℤ)),s,l P n,r P n,V,W,rp⟩:MacroFlankGateChart j)
        let G:=12*(1+4*(C+9))
        let coeff:=macroFlankClockCoefficient G B Bg f g ν
        (∃ ξ:{P // P∈F}→ℕ→ℝ→ℝ,∀ P,∀ n∈I P,(w P n).Selected Φ (ξ P n)) ∧
        ∀ ξ:{P // P∈F}→ℕ→ℝ→ℝ,(∀ P,∀ n∈I P,IntervalIntegrable ((w P n).curvature Φ (ξ P n)) volume (s+l P n) (s+r P n)) →
        ((∀ P,∀ n∈I P,∀ᵐ τ ∂volume.restrict (Ioc (s+l P n) (s+r P n)),(w P n).floor/2<(w P n).A τ →
           macroFlankAmplitudeGate (w P n).floor ((w P n).A τ)*
             (deriv ((w P n).energy Φ) τ+ν*(w P n).curvature Φ (ξ P n) τ)≤
             (w P n).price h f g (mside P n false) (mside P n true) τ) →
         (∀ P,∀ n∈I P,IntervalIntegrable ((w P n).gated Φ (ξ P n)) volume (s+l P n) (s+r P n)) ∧
         (∑ P,∑ n∈I P,∫ τ in (s+l P n)..(s+r P n),(w P n).gated Φ (ξ P n) τ)≤coeff*T*V^(3-1/28000:ℝ) ∧
         ∃ bad:Set ℝ,MeasurableSet bad ∧ clock*V^(4/3+4*(7/10000000000):ℝ)*(volume.restrict (Ioc (s+T) (s+2*T))).real bad≤
           3*(V^(4/3-3/10000000000-2*(1/10000000000):ℝ)/512)/8*T ∧
           ∀ τ,τ∉bad → ∀ P,∀ n∈I P,τ∈Icc (s+l P n) (s+r P n) → (w P n).floor≤(w P n).A τ →
             (w P n).curvature Φ (ξ P n) τ<((w P n).A τ)^3*V^(-30*(21/20000000):ℝ))) ∧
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

theorem RitzModeLedger.FrozenReference.live_curvature_clock {Φ:ℝ→ℝ} {Ct:ℝ} (Fro:RitzModeLedger.FrozenReference Φ Ct)
    : MacroFlankLiveCurvatureClock Φ := by
  classical
  obtain ⟨B₀,B,J,Bg,b₀,bp,jp,bgp,fromGate⟩:=Fro.live_gate_family
  refine ⟨B₀,B,J,Bg,b₀,bp,jp,bgp,?_⟩
  intro C f g ν clock Cp fp gp np clock0
  let G:=12*(1+4*(C+9))
  have Gp:0≤G:=by dsimp only [G];positivity
  let coeff:=macroFlankClockCoefficient G B Bg f g ν
  have coeff0:0≤coeff:=by
    have H:=macroFlankJumpConstant_nonneg
    have P:=macroFlankKernelCap_nonneg
    have b:=zero_le_one.trans bp;have b':=zero_le_one.trans bgp
    dsimp only [coeff,macroFlankClockCoefficient];positivity
  filter_upwards [fromGate,MacroFlankGateChart.selected_windows,
    macro_flank_physical_shape_clock clock coeff clock0 coeff0,
    macro_flank_short_window_scales,eventually_ge_atTop (1:ℝ)] with V share selection clockPay sizes v1
  intro h T W step φ hφ d α d1 p t ht x hx S j s L R HH I₀
  obtain ⟨short,K,eqK,closed,src,all⟩:=share d1 p t ht x hx
  refine ⟨short,K,eqK,closed,src,?_⟩
  intro m mp mh ml Y grid c
  obtain ⟨F,I,l,r,cost,disj,pay,⟨mside,plat,per,sumGate,sum⟩,live,cover⟩:=all m mp mh ml Y grid c C Cp
  refine ⟨F,I,l,r,cost,disj,pay,⟨mside,plat,per,sumGate,?_,sum⟩,live,cover⟩
  intro rp w G' coeff'
  have vp:=zero_lt_one.trans_le v1
  have hp:0<h:=by dsimp only [h];positivity
  let YP:=fun (P:{P // P∈F})=>Y (P.val.1*(m:ℤ))
  have times (P:{P // P∈F}) (n:ℕ) (hn:n∈I P):T≤l P n ∧ l P n≤r P n ∧ r P n≤2*T:=by
    obtain ⟨_,start,⟨lu,_⟩,stop,_,_⟩:=live P n hn
    exact ⟨start,lu,stop⟩
  have data (P:{P // P∈F}) (n:ℕ) (hn:n∈I P):=selection Fro p d1 ht hx src rp (YP P)
    (times P n hn).1 (times P n hn).2.1 (times P n hn).2.2 (grid _ (live P n hn).1).2.2.1 (live P n hn).2.2.2.2.1
  have choosePhase (P:{P // P∈F}) (n:ℕ):∃ ξ:ℝ→ℝ,n∈I P → (w P n).Selected Φ ξ:=by
    by_cases hn:n∈I P
    · obtain ⟨ξ,ok⟩:=(data P n hn).2.2.1;exact ⟨ξ,fun _=>ok⟩
    · exact ⟨0,fun h=>(hn h).elim⟩
  choose ξ hξ using choosePhase
  refine ⟨⟨ξ,hξ⟩,?_⟩
  intro xi ci active
  exact macro_flank_physical_chart_clock I Φ YP l r mside v1 hp (zero_le_one.trans bp) gp fp Gp (zero_le_one.trans bgp) np
    rp cost times per (fun P n hn side=>(plat P n hn side).2) sumGate sizes.2 (fun P n hn=>(data P n hn).1)
    (fun P n hn=>((live P n hn).2.2.2.2.2 rp).2.2.2) (fun P n hn=>(data P n hn).2.1)
    (fun P n hn=>(data P n hn).2.2.2 _ ((live P n hn).2.2.2.2.2 rp).2.2.2)
    (fun Z {_ _} ab st en A D win pos ii total=>clockPay Z ab st en A D win pos ii total) xi ci active

end KS.Stability
