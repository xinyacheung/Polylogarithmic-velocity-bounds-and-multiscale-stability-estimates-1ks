import KS.Stability.SeparatedScales.ReceiverWeakWide
import KS.Stability.SeparatedScales.ReceiverTranslateBad
import KS.Stability.JointWalls.PhysicalReceiverWindow
open Set MeasureTheory Filter SchwartzMap
namespace KS.Stability

/-- One measured bad set in laboratory time serves every spatial point of
the same physical clipped strip throughout its full duration. -/
theorem separated_scale_receiver_weak_wall_paths {cW δW : ℝ} (wc : cW≤1/1000000000) (wg : (3/10000000000+2/10000000000:ℝ)<4*cW/3) (wr : cW/3<δW) (wδ : δW≤1/3) (Γ F ζ : ℝ) (gp : 1≤Γ) (fp : 0≤F)
    (saving : ζ+(3/10000000000+2/10000000000:ℝ)<1/24000-1/1000000) :
    ∃ floor : ℝ,∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {amps : ℕ→ℝ} {n : ℕ} {d α : ℝ},
    1≤d → floor≤amps n → ∀ w : JointWallPhysicalReceiverWindow φ hφ amps n d α,
    let V:=amps n
    let h:=(V^(-(1/3:ℝ)))^4*V^(3/4:ℝ)
    let T:=h*V^((1/2:ℝ)/3000)
    let W:=4096*Γ*(V*T)
    let S:=2*T
    let s:=w.b-S
    let rad:=h*V*V^((1/2:ℝ)/6000)
    let step:=T*V^(1-(1/2:ℝ)/6000)
    let p:=w.history (Fin.last n)
    let j:=p.layer
    let H:=fun q=>physicalKSGalileanHeight φ hφ j.speed j.epoch (s+q)
    let I:=Finset.Icc ⌈(j.u+2*j.age*V)/step⌉ ⌊(j.v-2*j.age*V)/step⌋
    w.b-w.a=T → ∀ o : ℝ,(∀ u∈Icc w.a w.b,∀ g∈Icc (w.L u) (w.L u+w.D u),|g-(o+j.speed*u)|≤3*W) →
    ∃ (m : ℕ) (Y : ℤ→ℝ→ℝ) (bad : Set ℝ),0<m ∧ V^(1/24000:ℝ)/2≤(m:ℝ) ∧ (m:ℝ)≤V^(1/24000:ℝ) ∧
      (∀ i∈I,Y i 0=(i:ℝ)*step ∧ AbsolutelyContinuousOnInterval (Y i) 0 S ∧
        (∀ u∈Icc 0 S,∀ v∈Icc 0 S,|Y i u-Y i v|≤V*|u-v|) ∧ actualFiniteMarkerVelocity H j.u j.v h S (Y i)) ∧ MeasurableSet bad ∧
      F*V^(ζ+(3/10000000000+2/10000000000:ℝ))*((volume : Measure ℝ).restrict (Ioc w.a w.b)).real bad≤T ∧
      ∀ u∈Icc w.a w.b,u∉bad → ∀ g∈Icc (w.L u) (w.L u+w.D u),
        ¬receiverWeakFlankPoint φ hφ cW δW V u g →
        let z:=g-j.speed*(u-j.epoch)
        let q:=u-s
        ∃ i∈I,i%(m:ℤ)=0 ∧ |Y i q-z|≤h*V ∧ m≤(I.filter (fun k=>Y k q=Y i q)).card ∧
          receiverStrongFeet H T S j.u j.v h (2*h*(V^(1-1/1000000:ℝ)/8)) q (Y i q) ∧
          (∀ k∈I,k%(m:ℤ)=0 → Y k q=Y i q ∨ 4*rad+2*h*V< |Y k q-Y i q|) ∧
          ∀ rp : 0<rad,V^(1-(1/1000000:ℝ))/16≤physicalTwoFlankHalfJump φ hφ rad rp u (Y i q+j.speed*(u-j.epoch)) := by
  classical
  obtain ⟨floor,above⟩:=Filter.eventually_atTop.1
    (separated_scale_receiver_weak_wide wc wg wr wδ (12288*Γ) F ζ (by linarith) fp saving)
  refine ⟨max 1 floor,?_⟩
  intro φ hφ amps n d α d1 high w V h T W S s rad step p j H I dur o strip
  have V1 : 1≤V:=(le_max_left ..).trans high
  have vp:=zero_lt_one.trans_le V1
  have tp : 0<T:=by dsimp only [T,h];positivity
  have sp : 0<step:=mul_pos tp (Real.rpow_pos_of_pos vp _)
  obtain ⟨m,mp,ml,mh,use⟩:=above V ((le_max_right ..).trans high)
  have last : w.b∈Icc w.a w.b:=⟨w.ordered,le_rfl⟩
  have left : w.L w.b∈Icc (w.L w.b) (w.L w.b+w.D w.b):=⟨le_rfl,by linarith only [w.wide _ last]⟩
  obtain ⟨Y,grid,watch⟩:=use d1 p w.b (w.time _ last) _ (w.space _ w.b last _ left) 0
  obtain ⟨E,em,cost,good⟩:=watch (o+j.speed*j.epoch)
  have sa : s+T=w.a:=by dsimp only [s,S];linarith only [dur]
  have sb : s+S=w.b:=by dsimp only [s];ring
  obtain ⟨bm,price⟩:=separated_scale_receiver_translate_bad s T S E em
  rw [sa,sb] at price
  refine ⟨m,Y,_,mp,ml,mh,?_,bm,?_,?_⟩
  · intro i ii
    have ij:=Finset.mem_Icc.mp ii
    have l:=(Int.ceil_le.mp ij.1)
    have r:=(Int.le_floor.mp ij.2)
    have loc : (0:ℝ)+(i:ℝ)*step∈Icc (j.u+2*j.age*V) (j.v-2*j.age*V) := by
      rw [zero_add];exact ⟨(div_le_iff₀ sp).mp l,(le_div_iff₀ sp).mp r⟩
    simpa only [zero_add] using grid i loc
  · rw [price];exact cost
  intro u hu clean g hg hot z q
  have qu : s+q=u:=by dsimp only [q];ring
  have qi : q∈Icc T S:=⟨by linarith only [qu,sa,hu.1],by linarith only [qu,sb,hu.2]⟩
  have qe : q∉E:=by
    change -s+u∉E at clean
    rwa [show q= -s+u by dsimp only [q];ring]
  have near:=strip u hu g hg
  have shift : z-(o+j.speed*j.epoch)=g-(o+j.speed*u):=by dsimp only [z];ring
  have reach : |z-(o+j.speed*j.epoch)|≤(12288*Γ)*(V*T):=by rw [shift];convert near using 1; dsimp only [W]; ring
  have pay:=good q qi qe g
  dsimp only at pay
  rw [qu] at pay
  simpa only [sub_zero] using pay reach (Or.inr ⟨w.time _ hu,w.space _ u hu g hg⟩) hot

theorem separated_scale_receiver_weak_wall {cW δW : ℝ} (wc : cW≤1/1000000000) (wg : (3/10000000000+2/10000000000:ℝ)<4*cW/3) (wr : cW/3<δW) (wδ : δW≤1/3) (Γ F ζ : ℝ) (gp : 1≤Γ) (fp : 0≤F)
    (saving : ζ+(3/10000000000+2/10000000000:ℝ)<1/24000-1/1000000) :
    ∃ floor : ℝ,∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {amps : ℕ→ℝ} {n : ℕ} {d α : ℝ},
    1≤d → floor≤amps n → ∀ w : JointWallPhysicalReceiverWindow φ hφ amps n d α,
    let V:=amps n
    let h:=(V^(-(1/3:ℝ)))^4*V^(3/4:ℝ)
    let T:=h*V^((1/2:ℝ)/3000)
    let W:=4096*Γ*(V*T)
    let S:=2*T
    let s:=w.b-S
    let rad:=h*V*V^((1/2:ℝ)/6000)
    let step:=T*V^(1-(1/2:ℝ)/6000)
    let p:=w.history (Fin.last n)
    let j:=p.layer
    let H:=fun q=>physicalKSGalileanHeight φ hφ j.speed j.epoch (s+q)
    let I:=Finset.Icc ⌈(j.u+2*j.age*V)/step⌉ ⌊(j.v-2*j.age*V)/step⌋
    w.b-w.a=T → ∀ o : ℝ,(∀ u∈Icc w.a w.b,∀ g∈Icc (w.L u) (w.L u+w.D u),|g-(o+j.speed*u)|≤3*W) →
    ∃ (m : ℕ) (Y : ℤ→ℝ→ℝ) (bad : Set ℝ),0<m ∧ V^(1/24000:ℝ)/2≤(m:ℝ) ∧
      (∀ i∈I,actualFiniteMarkerVelocity H j.u j.v h S (Y i)) ∧ MeasurableSet bad ∧
      F*V^(ζ+(3/10000000000+2/10000000000:ℝ))*((volume : Measure ℝ).restrict (Ioc w.a w.b)).real bad≤T ∧
      ∀ u∈Icc w.a w.b,u∉bad → ∀ g∈Icc (w.L u) (w.L u+w.D u),
        ¬receiverWeakFlankPoint φ hφ cW δW V u g →
        let z:=g-j.speed*(u-j.epoch)
        let q:=u-s
        ∃ i∈I,i%(m:ℤ)=0 ∧ |Y i q-z|≤h*V ∧ m≤(I.filter (fun k=>Y k q=Y i q)).card ∧
          receiverStrongFeet H T S j.u j.v h (2*h*(V^(1-1/1000000:ℝ)/8)) q (Y i q) ∧
          (∀ k∈I,k%(m:ℤ)=0 → Y k q=Y i q ∨ 4*rad+2*h*V< |Y k q-Y i q|) ∧
          ∀ rp : 0<rad,V^(1-(1/1000000:ℝ))/16≤physicalTwoFlankHalfJump φ hφ rad rp u (Y i q+j.speed*(u-j.epoch)) := by
  obtain ⟨floor,wall⟩:=separated_scale_receiver_weak_wall_paths wc wg wr wδ Γ F ζ gp fp saving
  refine ⟨floor,?_⟩
  intro φ hφ amps n d α d1 high w V h T W S s rad step p j H I dur o strip
  obtain ⟨m,Y,bad,mp,ml,_,path,bm,fee,hot⟩:=wall d1 high w dur o strip
  exact ⟨m,Y,bad,mp,ml,fun i hi=>(path i hi).2.2.2,bm,fee,hot⟩
end KS.Stability
