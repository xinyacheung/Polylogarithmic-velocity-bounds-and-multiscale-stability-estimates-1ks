import KS.Stability.SeparatedScales.ReceiverEdgeFields
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- A visit to an actual receiver point provides interior room for every
age of its short trajectory, including both protected sample wings. -/
theorem macro_flank_window_interior {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {V d α T h W : ℝ} (V1 : 1≤V) (d1 : 1≤d) (_tp : 0<T) (small : T≤1/16)
    (htime : h≤T) (width : W≤V*T) (p : HLProtectedReceiver φ hφ V d α)
    {t x q : ℝ} (time : t∈Icc p.start p.finish) (space : |x-p.center t|≤3*p.width)
    (age : q∈Icc 0 (2*T)) (Z : ℝ→ℝ)
    (lip : ∀ u∈Icc 0 (2*T),|Z u-Z q|≤V*|u-q|)
    (visit : |Z q-(x-p.layer.speed*(t-p.layer.epoch))|≤h*V) :
    ∀ u∈Icc 0 (2*T),
    p.layer.u+2*p.layer.age*V≤Z u-4*W-2*h*V-V*u ∧
    Z u+4*W+2*h*V+V*u≤p.layer.v-2*p.layer.age*V := by
  obtain ⟨_,_,_,inside,_⟩:=p.room t time x space
  change x-p.layer.speed*(t-p.layer.epoch)∈Ioo (p.layer.u+8*p.layer.age*V) (p.layer.v-8*p.layer.age*V) at inside
  have v0:=zero_le_one.trans V1
  have A1 : 1≤p.layer.age:=by rw [p.age];exact Real.one_le_rpow V1 (zero_le_one.trans d1)
  have ample : 11*(T*V)≤6*(p.layer.age*V):=by
    have H:=mul_le_mul_of_nonneg_right (show 11*T≤6*p.layer.age by linarith only [small,A1]) v0
    linarith only [H]
  intro u hu
  have sep : |u-q|≤2*T:=abs_le.mpr ⟨by linarith only [hu.1,age.2],by linarith only [hu.2,age.1]⟩
  have diff:=(lip u hu).trans (mul_le_mul_of_nonneg_left sep v0)
  have hpay:=mul_le_mul_of_nonneg_right htime v0
  have upay:=mul_le_mul_of_nonneg_left hu.2 v0
  constructor <;> linarith only [inside.1,inside.2,(abs_le.mp visit).1,(abs_le.mp visit).2,
    (abs_le.mp diff).1,(abs_le.mp diff).2,hpay,upay,width,ample]
end KS.Stability
