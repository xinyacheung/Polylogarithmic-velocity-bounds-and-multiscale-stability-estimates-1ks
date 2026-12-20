import KS.Stability.Flanks.JumpWindow
import KS.Stability.Flanks.ScheduledReceiverWings
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- Apply the Galilean sample bound to the scheduled marker itself, at its
own time origin and on its original two flanks. -/
theorem macro_flank_registered_half_jump {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ}
    {V D α T h rad:ℝ} (v1:1≤V) (d1:1≤D) (tp:0<T) (small:T≤1/16)
    (hp:0<h) (htime:h≤T) (width:rad≤V*T) (large:1≤rad)
    (p:HLProtectedReceiver φ hφ V D α) {t x₀:ℝ} (ht:t∈Icc p.start p.finish)
    (hx₀:|x₀-p.center t|≤3*p.width) :
    let s:=t-2*T
    let j:=p.layer
    ∀ q∈Icc T (2*T),∀ g:ℝ,s+q∈Icc p.start p.finish → |g-p.center (s+q)|≤3*p.width →
    ∀ Y:ℝ→ℝ,(∀ u∈Icc 0 (2*T),∀ v∈Icc 0 (2*T),|Y u-Y v|≤V*|u-v|) →
    |Y q-(g-j.speed*(s+q-j.epoch))|≤h*V →
    ∀ l u:ℝ,T≤l → l≤u → u≤2*T →
    let A:=fun a=>physicalTwoFlankHalfJump φ hφ rad (by linarith) (s+a) (Y a+j.speed*(s+a-j.epoch))
    let C:=macroFlankJumpConstant*V^2/rad
    let c0:0≤C:=div_nonneg (mul_nonneg macroFlankJumpConstant_nonneg (sq_nonneg _)) (by linarith)
    LipschitzOnWith ⟨C,c0⟩ A (Icc l u) ∧ AbsolutelyContinuousOnInterval A l u ∧
      ∀ᵐ a:ℝ,a∈Icc l u → |deriv A a|≤C := by
  intro s j q hq g time space Y lip close l u hl hu stop A C c0
  let r:=V^(-(1/3:ℝ))
  have v0:=zero_le_one.trans v1
  have vp:=zero_lt_one.trans_le v1
  have age:1≤j.age:=by dsimp only [j];rw [p.age];exact Real.one_le_rpow v1 (zero_le_one.trans d1)
  have old:=p.room t ht x₀ hx₀
  obtain ⟨past,_,_,_,cap⟩:=old
  change 0<t-j.age-4*r^4 at past
  have inside:=macro_flank_window_interior v1 d1 tp small htime width p time space
    (show q∈Icc 0 (2*T) from ⟨tp.le.trans hq.1,hq.2⟩) Y
    (fun z hz=>lip z hz q ⟨tp.le.trans hq.1,hq.2⟩) close
  have nonneg : 0≤4*r^4:=by positivity
  have start:0<s+l:=by dsimp only [s];linarith
  have times {a:ℝ} (ha:a∈Icc l u):a∈Icc 0 (2*T):=⟨tp.le.trans (hl.trans ha.1),ha.2.trans stop⟩
  apply macro_flank_window_half_jump φ hφ (lt_of_lt_of_le zero_lt_one large) large v1 s j.speed j.epoch start hu Y
    (fun a ha b hb=>lip a (times ha) b (times hb))
  intro a ha y hy
  have wall:=inside a (times ha)
  let shift:=j.speed*(s+a-j.epoch)
  have yy:|y-(Y a+shift)|≤2*rad:=hy
  have sp:y-shift∈Icc (j.u-8*r) (j.v+8*r):=by
    have rr:0≤r:=Real.rpow_nonneg v0 _
    have ag:0≤j.age*V:=mul_nonneg (zero_le_one.trans age) v0
    have av:0≤V*a:=mul_nonneg v0 (times ha).1
    have hv:0≤h*V:=mul_nonneg hp.le v0
    constructor <;> linarith only [wall.1,wall.2,(abs_le.mp yy).1,(abs_le.mp yy).2,rr,ag,av,hv,large]
  have tm:s+a∈Icc (t-j.age-4*r^4) t:=by
    have near:=times ha
    dsimp only [s]
    exact ⟨by linarith only [near.1,small,age,nonneg],by linarith only [near.2]⟩
  have F:=cap (s+a) tm (y-shift) sp
  change |physicalKSHeightSlope φ hφ (s+a) ((y-shift)+shift)-j.speed|≤V at F
  simpa only [sub_add_cancel] using F

theorem macro_flank_scheduled_jump_scales :
    ∀ᶠ V:ℝ in atTop,
    let h:=(V^(-(1/3:ℝ)))^4*V^(3/4:ℝ)
    let T:=h*V^(1/6000:ℝ)
    let rad:=h*V*V^(1/12000:ℝ)
    1≤rad ∧ rad≤V*T := by
  filter_upwards [eventually_ge_atTop (1:ℝ)] with V v1
  intro h T rad
  have vp:=zero_lt_one.trans_le v1
  have vh:h=V^(-(7/12):ℝ):=by
    dsimp only [h]
    rw [←Real.rpow_mul_natCast vp.le,←Real.rpow_add vp];norm_num
  have vr:rad=V^(5/12+1/12000:ℝ):=by
    dsimp only [rad];rw [vh,show V^(-(7/12):ℝ)*V=V^(5/12:ℝ) by
      conv_lhs => rhs;rw [←Real.rpow_one V]
      rw [←Real.rpow_add vp];norm_num,←Real.rpow_add vp]
  refine ⟨vr.symm ▸ Real.one_le_rpow v1 (by norm_num),?_⟩
  have hpos:0<h:=by rw [vh];positivity
  have R:=Real.rpow_le_rpow_of_exponent_le v1 (by norm_num : (1/12000:ℝ)≤1/6000)
  dsimp only [rad,T];nlinarith only [mul_le_mul_of_nonneg_left R (mul_pos hpos vp).le]

end KS.Stability
