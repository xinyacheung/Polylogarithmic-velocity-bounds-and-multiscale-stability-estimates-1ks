import KS.Stability.Flanks.JumpLive
import KS.Stability.DeepWings.ActualShortLayerConstruction
import KS.Stability.DeepWings.ActualScheduledContactSource
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

structure MacroFlankShortSource {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ}
    (j jshort:PhysicalFiniteHeightLayer φ hφ) (s t h V E K:ℝ) : Prop where
  speed : jshort.speed=j.speed
  epoch : jshort.epoch=j.epoch
  lower : jshort.u=j.u
  upper : jshort.v=j.v
  first : jshort.a=s-h
  last : jshort.b=t
  age : jshort.age=h
  amplitude : (jshort.L:ℝ)=V
  positive : 0<jshort.a
  cap : ∀ τ∈Icc jshort.a jshort.b,∀ x∈Icc jshort.u jshort.v,
    |physicalKSGalileanVelocity φ hφ jshort.speed jshort.epoch τ x|≤V
  slope : ∀ τ∈Ioo jshort.a jshort.b,∀ x∈Ioo jshort.u jshort.v,∀ y∈Ioo jshort.u jshort.v,
    |physicalKSGalileanVelocity φ hφ jshort.speed jshort.epoch τ x-
      physicalKSGalileanVelocity φ hφ jshort.speed jshort.epoch τ y|≤K*|x-y|
  contact : ∀ τ∈Icc s t,let H:=physicalKSGalileanHeight φ hφ jshort.speed jshort.epoch τ
    ∀ y∈Ioo (jshort.u+4*h*V) (jshort.v-4*h*V),
    (∃ w,∀ x∈Icc jshort.u jshort.v,H y+w*(x-y)-(x-y)^2/(2*h)≤H x) →
    |jshort.ownLinearError (τ,y)|≤E

def MacroFlankClosedSlope {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ}
    (k:PhysicalFiniteHeightLayer φ hφ) (K:ℝ) : Prop :=
  ∀ τ∈Icc k.a k.b,∀ y∈Icc k.u k.v,
    |deriv (physicalKSHeightSlope φ hφ τ) (y+k.speed*(τ-k.epoch))|≤K

theorem macro_flank_common_short_source_quantitative :
    ∃ B₀ J:ℝ,1≤B₀ ∧ 1≤J ∧ ∀ᶠ V:ℝ in atTop,
    let r:=V^(-(1/3:ℝ))
    let h:=r^4*V^(3/4:ℝ)
    let T:=h*V^(1/6000:ℝ)
    ∀ {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ} {D α:ℝ},1≤D →
    ∀ p:HLProtectedReceiver φ hφ V D α,∀ t∈Icc p.start p.finish,∀ x,|x-p.center t|≤3*p.width →
    ∃ (jshort:PhysicalFiniteHeightLayer φ hφ) (K:ℝ),
      K=J*V^(4/3:ℝ) ∧ MacroFlankClosedSlope jshort K ∧
      MacroFlankShortSource p.layer jshort (t-2*T) t h V (B₀*V^(2-1/1000:ℝ)) K := by
  obtain ⟨B₀,bp,contact⟩:=actual_deep_wing_scheduled_contact_source
  obtain ⟨J,J1,jets⟩:=physicalKS_galilean_rectangle_jets_of_protected_amplitude
  refine ⟨B₀,J,bp,J1,?_⟩
  filter_upwards [contact,separated_scale_receiver_powers] with V paid pow
  have eqT : (1/2:ℝ)/3000=1/6000:=by norm_num
  simp only [eqT] at pow
  intro r h T φ hφ D α d1 p t ht x hx
  obtain ⟨v1,hp,hs,tp,ts,_⟩:=pow
  change 0<h at hp;change h≤1/16 at hs
  change 0<T at tp;change T≤1/16 at ts
  let j:=p.layer
  let s:=t-2*T
  have vp:=zero_lt_one.trans_le v1
  have rp:0<r:=Real.rpow_pos_of_pos vp _
  have rs:r^2≤1:=pow_le_one₀ rp.le (Real.rpow_le_one_of_one_le_of_nonpos v1 (by norm_num))
  have scale:(r^3)⁻¹=V:=by
    dsimp only [r];rw [←Real.rpow_mul_natCast vp.le,show -(1/3:ℝ)*(3:ℕ)= -1 by norm_num,Real.rpow_neg_one,inv_inv]
  obtain ⟨old,_,_,_,cap⟩:=p.room t ht x hx
  change 0<t-j.age-4*r^4 at old
  have age:1≤j.age:=by dsimp only [j];rw [p.age];exact Real.one_le_rpow v1 (zero_le_one.trans d1)
  have past:0<s-h-4*r^4:=by dsimp only [s];linarith
  have endp:s-h≤t:=by dsimp only [s];linarith
  have prot (τ:ℝ) (hτ:τ∈Icc (s-h-4*r^4) t) (y:ℝ) (hy:y∈Icc (j.u-8*r) (j.v+8*r)):
      |physicalKSGalileanVelocity φ hφ j.speed j.epoch τ y|≤V := by
    apply cap τ ⟨?_,hτ.2⟩ y hy
    dsimp only [s] at hτ;linarith only [hτ.1,ts,hs,age]
  obtain ⟨k,ks,ke,ka,kb,ku,kv,kh,kL⟩:=actual_deep_wing_construct_short_layer φ hφ endp j.huv hp rp rs past scale prot
  let K:=J/r^4
  have realpos:0<s-h:=by linarith only [past,pow_nonneg rp.le 4]
  have kvalue:K=J*V^(4/3:ℝ):=by
    dsimp only [K,r]
    rw [←Real.rpow_mul_natCast vp.le,show -(1/3:ℝ)*(4:ℕ)= -(4/3:ℝ) by norm_num,
      Real.rpow_neg vp.le,div_inv_eq_mul]
  have alljet (τ:ℝ) (hτ:τ∈Icc (s-h) t) (y:ℝ) (hy:y∈Icc j.u j.v):
      |deriv (physicalKSHeightSlope φ hφ τ) (y+j.speed*(τ-j.epoch))|≤K:=by
    have g:=jets φ hφ j.speed j.epoch rp rs past (fun τ hτ y hy=>by rw [scale];exact prot τ hτ y hy) τ hτ y hy 1 (by decide)
    simpa only [iteratedDeriv_one,K] using g
  refine ⟨k,K,kvalue,?_,ks,ke,ku,kv,ka,kb,kh,kL,ka.symm ▸ realpos,?_,?_,?_⟩
  · intro τ hτ y hy
    rw [ka,kb] at hτ;rw [ku,kv] at hy;rw [ks,ke]
    exact alljet τ hτ y hy
  · intro τ hτ y hy
    rw [ks,ke];rw [ka,kb] at hτ;rw [ku,kv] at hy
    apply prot τ ⟨by linarith only [hτ.1,pow_nonneg rp.le 4],hτ.2⟩ y
    exact ⟨by linarith only [hy.1,rp],by linarith only [hy.2,rp]⟩
  · intro τ hτ x hx y hy
    rw [ks,ke];rw [ka,kb] at hτ;rw [ku,kv] at hx hy
    let shift:=j.speed*(τ-j.epoch)
    let U:=physicalKSHeightSlope φ hφ τ
    have df:Differentiable ℝ U:=(physicalKSHeightSlope_space_contDiff_four φ hφ (realpos.trans hτ.1)).differentiable (by norm_num)
    have jet(z:ℝ) (hz:z∈Icc (j.u+shift) (j.v+shift)):‖deriv U z‖≤K:=by
      have g:=alljet τ ⟨hτ.1.le,hτ.2.le⟩ (z-shift)
        (show z-shift∈Icc j.u j.v from ⟨by linarith [hz.1],by linarith [hz.2]⟩)
      simpa only [shift,sub_add_cancel,Real.norm_eq_abs,U] using g
    have H:=(convex_Icc (j.u+shift) (j.v+shift)).norm_image_sub_le_of_norm_deriv_le
      (fun z _=>df z) jet (show y+shift∈Icc (j.u+shift) (j.v+shift) from ⟨by linarith [hy.1],by linarith [hy.2]⟩)
      (show x+shift∈Icc (j.u+shift) (j.v+shift) from ⟨by linarith [hx.1],by linarith [hx.2]⟩)
    simpa only [physicalKSGalileanVelocity,U,shift,sub_sub_sub_cancel_right,add_sub_add_right_eq_sub,Real.norm_eq_abs] using H
  · intro τ hτ
    apply paid k kh kL (a:=s-h) (by linarith only [hτ.1]) past
    intro v hv y hy;rw [ks,ke];rw [ku,kv] at hy;exact prot v ⟨hv.1,hv.2.trans hτ.2⟩ y hy

theorem macro_flank_common_short_source :
    ∃ B₀:ℝ,1≤B₀ ∧ ∀ᶠ V:ℝ in atTop,
    let r:=V^(-(1/3:ℝ))
    let h:=r^4*V^(3/4:ℝ)
    let T:=h*V^(1/6000:ℝ)
    ∀ {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ} {D α:ℝ},1≤D →
    ∀ p:HLProtectedReceiver φ hφ V D α,∀ t∈Icc p.start p.finish,∀ x,|x-p.center t|≤3*p.width →
    ∃ (jshort:PhysicalFiniteHeightLayer φ hφ) (K:ℝ),
      MacroFlankShortSource p.layer jshort (t-2*T) t h V (B₀*V^(2-1/1000:ℝ)) K := by
  obtain ⟨B₀,J,bp,_,supply⟩:=macro_flank_common_short_source_quantitative
  refine ⟨B₀,bp,?_⟩
  filter_upwards [supply] with V H
  intro r h T φ hφ D α D1 p t ht x hx
  obtain ⟨k,K,_,_,data⟩:=H D1 p t ht x hx
  exact ⟨k,K,data⟩

end KS.Stability
