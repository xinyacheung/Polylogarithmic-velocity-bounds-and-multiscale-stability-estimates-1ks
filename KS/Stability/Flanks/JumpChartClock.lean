import KS.Stability.Flanks.JumpChartPower
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal
namespace KS.Stability

noncomputable def macroFlankClockCoefficient (G B Bg f g ν:ℝ):ℝ:=
  ((2*(2+31/25:ℝ)^2)*G+G*(f+2*g*B)+
    2*macroFlankJumpConstant*(G*(Bg+(2+12*macroFlankKernelCap)*(2*B)))/(1/16:ℝ))/ν

/-- Fixed physical paths, phased tests and platforms. Only the remaining
positive-gate forward balance enters the measure of bad times. -/
theorem macro_flank_physical_chart_clock {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ}
    {j:PhysicalFiniteHeightLayer φ hφ} {ι:Type*} [Fintype ι] (I:ι→Finset ℕ)
    (Φ:ℝ→ℝ) (Y:ι→ℝ→ℝ) (l r:ι→ℕ→ℝ) (m:ι→ℕ→Bool→ℝ→ℝ)
    {V h s B Bg G f g ν clock:ℝ} (v1:1≤V) (hp:0<h) (bp:0≤B) (gp:0≤g) (fp:0≤f) (Gp:0≤G)
    (b0:0≤Bg) (np:0<ν) :
    let T:=h*V^(1/6000:ℝ);let W:=h*V*V^(1/12000:ℝ)
    ∀ rp:0<W,
    let w:=fun i n=>(⟨Y i,s,l i n,r i n,V,W,rp⟩:MacroFlankGateChart j)
    let coeff:=macroFlankClockCoefficient G B Bg f g ν
    let _win:=Finset.univ.sigma I
    let J:=fun i n=>macroFlankGateMajorant j (Y i) (m i n false) (m i n true) s V h W Bg
    ((∑ i,(I i).card):ℝ)*(V^2*W)≤G*T*V^(3-1/24000:ℝ) →
    (∀ i,∀ n∈I i,T≤l i n ∧ l i n≤r i n ∧ r i n≤2*T) →
    (∀ i,∀ n∈I i,MacroFlankGateComparison j Φ (Y i) (m i n false) (m i n true) s (l i n) (r i n) V h T W Bg B) →
    (∀ i,∀ n∈I i,∀ side:Bool,MacroFlankPlatformRegular j (Y i) (m i n side) s (l i n) (r i n) V h W (if side then 1 else -1) ∧
      macroFlankVarianceIntegral j (Y i) (m i n side) s (l i n) (r i n) V h W (if side then 1 else -1)≤B*T*W*V^(2-2/24000:ℝ)) →
    (∑ i,∑ n∈I i,∫ τ in (s+l i n)..(s+r i n),J i n τ)≤G*(Bg+(2+12*macroFlankKernelCap)*(2*B))*T*W*V^(2-1/24000:ℝ) →
    40*h*V≤W →
    (∀ i,∀ n∈I i,j.u+9*h*V≤j.v-9*h*V) →
    (∀ i,∀ n∈I i,LipschitzOnWith ⟨macroFlankJumpConstant*V^2/W,div_nonneg (mul_nonneg macroFlankJumpConstant_nonneg (sq_nonneg _)) rp.le⟩ (w i n).A (Icc (s+l i n) (s+r i n))) →
    (∀ i,∀ n∈I i,(w i n).energy Φ (s+l i n)≤(2*(2+31/25:ℝ)^2)*(V^2*W)) →
    (∀ i,∀ n∈I i,AbsolutelyContinuousOnInterval ((w i n).energy Φ) (s+l i n) (s+r i n)) →
    (∀ (Z:Finset (Σ _i:ι,ℕ)) {a b:ℝ},a≤b → ∀ (start stop:(Σ _i:ι,ℕ)→ℝ) (A D:(Σ _i:ι,ℕ)→ℝ→ℝ),
      (∀ i∈Z,a≤start i ∧ start i≤stop i ∧ stop i≤b) →
      let gate:=fun i t=>macroFlankAmplitudeGate (V^(1-1/1000000:ℝ)/16) (A i t)*D i t
      (∀ i∈Z,∀ t∈Ioc (start i) (stop i),0≤D i t) →
      (∀ i∈Z,IntervalIntegrable (gate i) volume (start i) (stop i)) →
      (∑ i∈Z,∫ t in start i..stop i,gate i t)≤coeff*(b-a)*V^(3-1/28000:ℝ) →
      ∃ bad:Set ℝ,MeasurableSet bad ∧ clock*V^(4/3+4*(7/10000000000):ℝ)*(volume.restrict (Ioc a b)).real bad≤
        3*(V^(4/3-3/10000000000-2*(1/10000000000):ℝ)/512)/8*(b-a) ∧
        ∀ t,t∉bad → ∀ e∈Z,t∈Icc (start e) (stop e) → V^(1-1/1000000:ℝ)/16≤A e t →
          D e t<(A e t)^3*V^(-30*(21/20000000):ℝ)) →
    ∀ ξ:ι→ℕ→ℝ→ℝ,
    (∀ i,∀ n∈I i,IntervalIntegrable ((w i n).curvature Φ (ξ i n)) volume (s+l i n) (s+r i n)) →
    (∀ i,∀ n∈I i,∀ᵐ τ ∂volume.restrict (Ioc (s+l i n) (s+r i n)),(w i n).floor/2<(w i n).A τ →
      macroFlankAmplitudeGate (w i n).floor ((w i n).A τ)*(deriv ((w i n).energy Φ) τ+ν*(w i n).curvature Φ (ξ i n) τ)≤
        (w i n).price h f g (m i n false) (m i n true) τ) →
    (∀ i,∀ n∈I i,IntervalIntegrable ((w i n).gated Φ (ξ i n)) volume (s+l i n) (s+r i n)) ∧
    (∑ i,∑ n∈I i,∫ τ in (s+l i n)..(s+r i n),(w i n).gated Φ (ξ i n) τ)≤coeff*T*V^(3-1/28000:ℝ) ∧
    ∃ bad:Set ℝ,MeasurableSet bad ∧ clock*V^(4/3+4*(7/10000000000):ℝ)*(volume.restrict (Ioc (s+T) (s+2*T))).real bad≤
      3*(V^(4/3-3/10000000000-2*(1/10000000000):ℝ)/512)/8*T ∧
      ∀ τ,τ∉bad → ∀ i,∀ n∈I i,τ∈Icc (s+l i n) (s+r i n) → (w i n).floor≤(w i n).A τ →
        (w i n).curvature Φ (ξ i n) τ<((w i n).A τ)^3*V^(-30*(21/20000000):ℝ) := by
  classical
  intro T W rp w coeff win J count times family reg sum wide cd lip init ac clockPay ξ ci pay
  have vp:=zero_lt_one.trans_le v1
  have tp:0<T:=by dsimp only [T];positivity
  have kc:=macroFlankKernelCap_nonneg
  have hb:0≤G*(Bg+(2+12*macroFlankKernelCap)*(2*B)):=by positivity
  have actual (i:ι) (n:ℕ) (hn:n∈I i):= (w i n).local_balance Φ (ξ i n) (m i n false) (m i n true)
    v1 (times i n hn).2.1 fp gp (family i n hn) (by intro side;cases side <;> exact (reg i n hn _).1)
    (cd i n hn) hp wide (lip i n hn) (ac i n hn) (ci i n hn) (pay i n hn)
  have prices (i:ι) (n:ℕ) (hn:n∈I i):= (w i n).price_integral (m i n false) (m i n true)
    vp (times i n hn).2.1 (T:=T) (by change s+r i n-(s+l i n)≤T;linarith only [(times i n hn).1,(times i n hn).2.2])
    fp gp (by intro side;cases side <;> exact reg i n hn _)
  let N:=fun i n=>∫ τ in (s+l i n)..(s+r i n),(w i n).gated Φ (ξ i n) τ
  have total:=macro_flank_chart_sum I v1 hp bp hb Gp fp gp (show 0≤2*(2+31/25:ℝ)^2 by norm_num) np
    (fun i n=>(w i n).energy Φ (s+l i n)) (fun i n=>∫ τ in (s+l i n)..(s+r i n),(w i n).price h f g (m i n false) (m i n true) τ)
    (fun i n=>∫ τ in (s+l i n)..(s+r i n),J i n τ) N count init prices sum (fun i n hn=>(actual i n hn).2)
  have integral (i:ι) (n:ℕ) (hn:n∈I i):= (actual i n hn).1
  refine ⟨integral,total,?_⟩
  let st:=fun e:Σ _i:ι,ℕ =>s+l e.1 e.2
  let en:=fun e:Σ _i:ι,ℕ =>s+r e.1 e.2
  let A:=fun e:Σ _i:ι,ℕ =>(w e.1 e.2).A
  let D:=fun e:Σ _i:ι,ℕ =>(w e.1 e.2).curvature Φ (ξ e.1 e.2)
  have span:s+2*T-(s+T)=T:=by ring
  obtain ⟨bad,mb,cost,good⟩:=clockPay win (a:=s+T) (b:=s+2*T) (by linarith) st en A D
    (fun e he=>by obtain ⟨lo,mid,hi⟩:=times e.1 e.2 (Finset.mem_sigma.mp he).2
                  exact ⟨add_le_add_right lo s,add_le_add_right mid s,add_le_add_right hi s⟩)
    (fun e he τ ht=>intervalIntegral.integral_nonneg ((w e.1 e.2).box (times _ _ (Finset.mem_sigma.mp he).2).2.1 vp.le)
      (fun x _=>sq_nonneg _)) (fun e he=>integral _ _ (Finset.mem_sigma.mp he).2)
    (by rw [span];dsimp only [win];rw [Finset.sum_sigma]
        change (∑ i,∑ n∈I i,N i n)≤coeff*T*V^(3-1/28000:ℝ)
        exact total)
  refine ⟨bad,mb,by rwa [span] at cost,?_⟩
  intro τ outside i n hn hh active
  exact good τ outside ⟨i,n⟩ (Finset.mem_sigma.mpr ⟨Finset.mem_univ _,hn⟩) hh active

end KS.Stability
