import KS.Stability.Estimates.ShortShallowPressureMacroMark
import KS.Stability.SeparatedScales.ReceiverPowers
import KS.Stability.FiniteIntervals.HLAdaptiveTree
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- A single fixed physical macro-grid covers every hot laboratory point
over the entire last half-window. Geometry and amplitude come from the actual
protected room at the terminal endpoint. -/
theorem separated_scale_receiver_pressure :
    ∀ᶠ V : ℝ in atTop,
    let r:=V^(-(1/3:ℝ))
    let h:=r^4*V^(3/4:ℝ)
    let T₀:=h*V^((1/2:ℝ)/3000)
    let S:=2*T₀
    let rad:=h*V*V^((1/2:ℝ)/6000)
    let step:=T₀*V^(1-(1/2:ℝ)/6000)
    ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {d α : ℝ},1≤d →
      ∀ p : HLProtectedReceiver φ hφ V d α,
      ∀ t∈Icc p.start p.finish,∀ x,|x-p.center t|≤3*p.width → ∀ o : ℝ,
      let j:=p.layer
      let A:=j.age
      let L:=j.u+2*A*V
      let R:=j.v-2*A*V
      let s:=t-S
      let H:=fun τ=>physicalKSGalileanHeight φ hφ j.speed j.epoch (s+τ)
      ∃ Y : ℤ→ℝ→ℝ,
        (∀ i : ℤ,o+i*step∈Icc L R → Y i 0=o+i*step ∧ AbsolutelyContinuousOnInterval (Y i) 0 S ∧
          (∀ τ∈Icc 0 S,∀ u∈Icc 0 S,|Y i τ-Y i u|≤V*|τ-u|) ∧ actualFiniteMarkerVelocity H j.u j.v h S (Y i)) ∧
        ∀ u∈Icc (t-T₀) t,∀ xlab : ℝ,
          let T:=u-s
          let z:=xlab-j.speed*(u-j.epoch)
          (z∈Icc (j.u+4*A*V) (j.v-4*A*V) ∨ (u∈Icc p.start p.finish ∧ |xlab-p.center u|≤3*p.width)) → V^(4/3-(3/10000000000+2/10000000000):ℝ)/4096<deriv (physicalKSHeightSlope φ hφ u) xlab →
          ∃ i : ℤ,o+i*step∈Icc L R ∧ |Y i T-z|≤h*V ∧
            (∃ c∈Icc L R,∃ b∈Icc L R,step<b-c ∧ ∀ k : ℤ,o+k*step∈Ioo c b → Y k T=Y i T) ∧
            ((∃ k : ℤ,o+k*step∈Icc L R ∧ Y k T≠Y i T ∧ |Y k T-Y i T|≤4*rad+2*h*V) ∨
              ∀ rp : 0<rad,V^(1-2*(1/1000000:ℝ))/2≤physicalTwoFlankHalfJump φ hφ rad rp u (Y i T+j.speed*(u-j.epoch))) := by
  filter_upwards [separated_scale_receiver_powers,
    short_positive_pressure_macro_mark (κ:=1/2) (θ:=1/1000000) (j:=3/4) (loss:=3/10000000000+2/10000000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)] with V pars source
  intro r h T₀ S rad step φ hφ d α d1 p t ht x hx o j A L R s H
  obtain ⟨V1,hp,hs,Tp,Ts,bp,bs,_⟩:=pars
  change h≤1/16 at hs
  change T₀≤1/16 at Ts
  let b:=h*V^((1/2:ℝ)/6000)
  change b≤1/16 at bs
  have radEq : rad=b*V := by dsimp only [b,rad];ring
  have vp:=zero_lt_one.trans_le V1
  have A1 : 1≤A:=by change 1≤p.layer.age;rw [p.age];exact Real.one_le_rpow V1 (zero_le_one.trans d1)
  have av:=mul_nonneg (zero_le_one.trans A1) vp.le
  obtain ⟨old,_,_,inner,cap⟩:=p.room t ht x hx
  change 0<t-A-4*r^4 at old
  change x-j.speed*(t-j.epoch)∈Ioo (j.u+8*A*V) (j.v-8*A*V) at inner
  have time : 0<s-h-4*r^4:=by dsimp only [s,S];linarith only [old,hs,Ts,A1]
  have lr : L≤R:=by dsimp only [L,R];linarith only [inner.1,inner.2,av]
  have size : 5*h+2*S<2*A := by dsimp only [S];linarith only [hs,Ts,A1]
  have span:=mul_lt_mul_of_pos_right size vp
  have left : j.u+(5*h+S)*V<L-V*S:=by dsimp only [L];nlinarith only [span]
  have right : R+V*S<j.v-(5*h+S)*V:=by dsimp only [R];nlinarith only [span]
  obtain ⟨Y,grid,use⟩:=source φ hφ j.speed j.epoch s j.u j.v L R o time lr left right (by
    intro u hu z hz
    apply cap u _ z hz
    change u∈Icc (t-A-4*r^4) t
    change u∈Icc (t-2*T₀-h-4*r^4) (t-2*T₀+2*T₀) at hu
    exact ⟨by linarith only [hu.1,hs,Ts,A1],by linarith only [hu.2]⟩)
  refine ⟨Y,grid,?_⟩
  intro u hu xlab T z near hot
  have hT : T∈Icc T₀ S:=by dsimp only [T,s,S];constructor <;> linarith only [hu.1,hu.2]
  have eq : s+T=u:=by dsimp only [T];ring
  have lab : z+j.speed*(u-j.epoch)=xlab:=by dsimp only [z];ring
  have small : 4*b+3*h+T≤2*A:=by
    change T∈Icc T₀ (2*T₀) at hT;linarith only [bs,hs,hT.2,Ts,A1]
  have bound:=mul_le_mul_of_nonneg_right small vp.le
  have zin : z∈Icc (j.u+4*A*V) (j.v-4*A*V) := by
    rcases near with pre|⟨ou,obs⟩
    · exact pre
    obtain ⟨_,_,_,inside,_⟩:=p.room u ou xlab obs
    change z∈Ioo (j.u+8*A*V) (j.v-8*A*V) at inside
    constructor <;> linarith only [inside.1,inside.2,av]
  have row:=use T hT z
  rw [eq,lab] at row
  apply row _ _ hot
  · change j.u+2*A*V≤z-4*rad-3*h*V-V*T;rw [radEq];nlinarith only [zin.1,bound]
  · change z+4*rad+3*h*V+V*T≤j.v-2*A*V;rw [radEq];nlinarith only [zin.2,bound]

end KS.Stability
