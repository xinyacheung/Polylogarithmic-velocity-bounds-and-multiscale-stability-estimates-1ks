import KS.Stability.Flanks.PhysicalWindowWings
import KS.Stability.Flanks.WindowInterior
import KS.Stability.DeepWings.ActualFixedMarkerPrefix
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

def MacroFlankRealWingOscillation {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (j : PhysicalFiniteHeightLayer φ hφ) (t z V h W : ℝ) : Prop :=
  let shift:=j.speed*(t-j.epoch)
  let G:=fun x=>physicalKSHeight φ hφ t x-j.speed*x
  ∀ q∈({(z+2*h*V,z+(5/2)*W),(z-(5/2)*W,z-2*h*V)} : Set (ℝ×ℝ)),
  ∀ x∈Icc (q.1-h*V+shift) (q.2+h*V+shift),∀ y∈Icc (q.1-h*V+shift) (q.2+h*V+shift),
  ∀ v w : ℝ,v∈Icc (j.u+shift) (j.v+shift) → w∈Icc (j.u+shift) (j.v+shift) →
  (∀ f∈Icc (j.u+shift) (j.v+shift),shallowForesightAction G h x v≤shallowForesightAction G h x f) →
  (∀ f∈Icc (j.u+shift) (j.v+shift),shallowForesightAction G h y w≤shallowForesightAction G h y f) →
  |(x-v)/h-(y-w)/h|≤2*V^(1-1/24000:ℝ)

theorem macro_flank_receiver_window_wings :
    ∀ᶠ V : ℝ in atTop,
    let r:=V^(-(1/3:ℝ))
    let h:=r^4*V^(3/4:ℝ)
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
    let I:=Finset.Icc ⌈L/step⌉ ⌊U/step⌋
    ∀ (m : ℕ),0<m → (m:ℝ)≤V^(1/24000:ℝ) → ∀ Y : ℤ→ℝ→ℝ,
    (∀ i∈I,Y i 0=(i:ℝ)*step ∧ AbsolutelyContinuousOnInterval (Y i) 0 S ∧
      (∀ u∈Icc 0 S,∀ v∈Icc 0 S,|Y i u-Y i v|≤V*|u-v|) ∧ actualFiniteMarkerVelocity H j.u j.v h S (Y i)) →
    ∀ q∈Icc T S,∀ i∈I,i%(m:ℤ)=0 →
    L≤Y i q-4*W-2*h*V-V*q → Y i q+4*W+2*h*V+V*q≤U →
    (∀ k∈I,k%(m:ℤ)=0 → Y k q=Y i q ∨ 3*W< |Y k q-Y i q|) →
    MacroFlankRealWingOscillation j (s+q) (Y i q) V h W := by
  have src:=macro_flank_physical_window_wings (κ:=1/2) (j:=3/4) (by norm_num) (by norm_num) (by norm_num)
  have e₁ : (1/2:ℝ)/3000=1/6000:=by norm_num
  have e₂ : (1/2:ℝ)/6000=1/12000:=by norm_num
  have e₃ : (1/2:ℝ)/12000=1/24000:=by norm_num
  filter_upwards [src,separated_scale_receiver_powers] with V wing powers
  simp only [e₁,e₂,e₃] at wing powers
  intro r h T W step φ hφ d α d1 p t ht x hx S j s L U H I m mp mh Y grid q age i ii div left right iso
  obtain ⟨V1,hp,hs,tp,ts,_⟩:=powers
  change 0<h at hp
  change h≤1/16 at hs
  change 0<T at tp
  change T≤1/16 at ts
  have vp:=zero_lt_one.trans_le V1
  have sp : 0<step:=by dsimp only [step];positivity
  have A1 : 1≤j.age:=by change 1≤p.layer.age;rw [p.age];exact Real.one_le_rpow V1 (zero_le_one.trans d1)
  obtain ⟨old,_,_,inner,cap⟩:=p.room t ht x hx
  change 0<t-j.age-4*r^4 at old
  change x-j.speed*(t-j.epoch)∈Ioo (j.u+8*j.age*V) (j.v-8*j.age*V) at inner
  have av:=mul_nonneg (zero_le_one.trans A1) vp.le
  have LR : L≤U:=by dsimp only [L,U];linarith only [inner.1,inner.2,av]
  have early : 0<s-h-4*r^4:=by dsimp only [s,S];linarith only [old,hs,ts,A1]
  have qs : q≤2*T:=age.2
  have qp:=tp.le.trans age.1
  have room:=mul_lt_mul_of_pos_right (show 5*h+2*q<2*j.age by linarith only [hs,ts,qs,A1]) vp
  have c (z : ℝ) (hz : z∈Icc (s-h-4*r^4) (s+q)) (y : ℝ) (hy : y∈Icc (j.u-8*r) (j.v+8*r)) :
      |physicalKSGalileanVelocity φ hφ j.speed j.epoch z y|≤V := by
    apply cap z _ y hy
    change z∈Icc (t-j.age-4*r^4) t
    change z∈Icc (t-2*T-h-4*r^4) (t-2*T+q) at hz
    exact ⟨by linarith only [hz.1,hs,ts,A1],by linarith only [hz.2,qs]⟩
  have mem (k : ℤ) : k∈I ↔ 0+(k:ℝ)*step∈Icc L U:=by
    simp only [I,Finset.mem_Icc,Int.ceil_le,Int.le_floor,zero_add,Set.mem_Icc]
    exact and_congr (div_le_iff₀ sp) (le_div_iff₀ sp)
  have full:=actual_deep_wing_fixed_marker_prefix H j.u j.v h L U 0 step V Y qp age.2 (by
    intro k hk;simpa only [zero_add] using grid k ((mem k).mpr hk))
  exact wing m mp mh q age φ hφ j.speed j.epoch s j.u j.v L U 0 early LR
    (by dsimp only [L];linarith only [room]) (by dsimp only [U];linarith only [room]) c Y
    full i ((mem i).mp ii) div left right (fun k hk=>iso k ((mem k).mpr hk))
end KS.Stability
