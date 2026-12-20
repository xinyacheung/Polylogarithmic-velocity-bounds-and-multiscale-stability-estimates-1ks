import KS.Stability.SeparatedScales.ReceiverShallowWeighted
import KS.Stability.SeparatedScales.ReceiverPressure
import KS.Stability.SeparatedScales.ReceiverPowers
import KS.Stability.FiniteIntervals.HLAdaptiveTree
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

def receiverWeakFlankPoint (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (c δ V t X : ℝ) : Prop :=
  let R:=V^(-1/3+δ)
  let K:=V^(1-c)
  ∀ hr : 0<R,
    let q:=physicalTwoFlankWeight φ hφ R hr K (31/25) (5/4)
    let U:=physicalKSHeightSlope φ hφ t
    let g:=deriv (fun y=> -(Real.log (q t y))/2)
    let loss : ℝ:=3/10000000000+2/10000000000
    146*(g X)^4+36*(deriv g X)^2≤V^(4/3-loss)/65536 ∧ 72*(g X)^2≤V^(2/3-loss/2)/65536 ∧
      |deriv U X/2+(deriv (fun s=>q s X) t+U X*deriv (q t) X)/(2*q t X)|≤V^(4/3-loss)/65536

theorem separated_scale_receiver_weak_inputs {c δ : ℝ} (weak : c≤1/1000000000)
    (gain : (3/10000000000+2/10000000000:ℝ)<4*c/3) (sample : c/3<δ) (radius : δ≤1/3) :
    ∀ᶠ V : ℝ in atTop,
    let r:=V^(-(1/3:ℝ))
    let h:=r^4*V^(3/4:ℝ)
    let T₀:=h*V^((1/2:ℝ)/3000)
    let S:=2*T₀
    let rad:=h*V*V^((1/2:ℝ)/6000)
    ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {d α : ℝ},1≤d →
      ∀ p : HLProtectedReceiver φ hφ V d α,
      ∀ t∈Icc p.start p.finish,∀ x,|x-p.center t|≤3*p.width →
      let j:=p.layer
      let A:=j.age
      let L:=j.u+2*A*V
      let R:=j.v-2*A*V
      let s:=t-S
      let H:=fun τ=>physicalKSGalileanHeight φ hφ j.speed j.epoch (s+τ)
        ∀ u∈Icc (t-T₀) t,∀ xlab : ℝ,
          let T:=u-s
          let z:=xlab-j.speed*(u-j.epoch)
          (z∈Icc (j.u+4*A*V) (j.v-4*A*V) ∨ (u∈Icc p.start p.finish ∧ |xlab-p.center u|≤3*p.width)) → ¬receiverWeakFlankPoint φ hφ c δ V u xlab →
          0<s-h-4*r^4 ∧ L≤R ∧ j.u+(5*h+T)*V<L-V*T ∧ R+V*T<j.v-(5*h+T)*V ∧
          L≤z-4*rad-3*h*V-V*T ∧ z+4*rad+3*h*V+V*T≤R ∧
          (∀ τ∈Icc (s-h-4*r^4) (s+T),∀ v∈Icc (j.u-8*r) (j.v+8*r),
              |physicalKSGalileanVelocity φ hφ j.speed j.epoch τ v|≤V) ∧
          h*V^(2-1/1000000:ℝ)≤H T z-twoFootEnvelopeIn (H T) h j.u j.v z := by
  let loss : ℝ:=3/10000000000+2/10000000000
  filter_upwards [separated_scale_receiver_powers,
    separated_scale_receiver_shallow_weighted weak gain sample radius] with V pars shallow
  intro r h T₀ S rad φ hφ d α d1 p t ht x hx j A L R s H
  have vp:=zero_lt_one.trans_le pars.1
  obtain ⟨V1,hp,hs,Tp,Ts,bp,bs,_⟩:=pars
  change h≤1/16 at hs
  change T₀≤1/16 at Ts
  let b:=h*V^((1/2:ℝ)/6000)
  change b≤1/16 at bs
  have radEq : rad=b*V := by dsimp only [b,rad];ring
  have me : (r^3)⁻¹=V := by dsimp only [r];rw [←Real.rpow_natCast _ 3,←Real.rpow_mul vp.le];norm_num;rw [Real.rpow_neg_one,inv_inv]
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
  have tpos : 0<T := (show 0<T₀ from Tp).trans_le hT.1
  have incl : Icc 0 T⊆Icc 0 S:=Icc_subset_Icc le_rfl hT.2
  have spanT:=mul_le_mul_of_nonneg_right hT.2 vp.le
  have lT : j.u+(5*h+T)*V<L-V*T := by nlinarith only [left,spanT]
  have rT : R+V*T<j.v-(5*h+T)*V := by nlinarith only [right,spanT]
  have xl : L≤z-4*rad-3*h*V-V*T := by dsimp only [L];rw [radEq];nlinarith only [zin.1,bound]
  have xr : z+4*rad+3*h*V+V*T≤R := by dsimp only [R];rw [radEq];nlinarith only [zin.2,bound]
  have capT (τ : ℝ) (hτ : τ∈Icc (s-h-4*r^4) (s+T)) (v : ℝ) (hv : v∈Icc (j.u-8*r) (j.v+8*r)) :
      |physicalKSGalileanVelocity φ hφ j.speed j.epoch τ v|≤V := by
    apply cap τ _ v hv
    change τ∈Icc (t-A-4*r^4) t
    change τ∈Icc (t-2*T₀-h-4*r^4) (t-2*T₀+T) at hτ
    change T∈Icc T₀ (2*T₀) at hT
    exact ⟨by linarith only [hτ.1,hs,Ts,A1],by linarith only [hτ.2,hT.2]⟩
  have deep : h*V^(2-1/1000000:ℝ)≤H T z-twoFootEnvelopeIn (H T) h j.u j.v z := by
    by_contra! mild
    have g:=mul_lt_mul_of_pos_right (show 4*h<4*A by linarith only [hs,A1]) vp
    have raw:=shallow φ hφ j.speed j.epoch (s-h) (s+T) j.u j.v z (by linarith only [tpos]) time
      (by change z∈Ioo (j.u+4*h*(r^3)⁻¹) (j.v-4*h*(r^3)⁻¹);rw [me];constructor <;> nlinarith only [zin.1,zin.2,g])
      (fun τ hτ v hv=>by rw [me];exact capT τ hτ v hv)
    have power : h*V^2*V^(-(1/1000000:ℝ))=h*V^(2-1/1000000:ℝ) := by
      rw [mul_assoc,←Real.rpow_natCast V 2,←Real.rpow_add vp];norm_num [sub_eq_add_neg]
    have bad:=raw (by rw [me,power];exact mild.le)
    rw [eq,lab] at bad
    exact hot bad
  exact ⟨time,lr,lT,rT,xl,xr,capT,deep⟩

end KS.Stability
