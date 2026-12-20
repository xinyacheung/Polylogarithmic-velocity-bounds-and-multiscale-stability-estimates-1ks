import KS.Stability.Flanks.JumpChartSelection
import KS.Stability.Flanks.WingSamplePrice
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability.MacroFlankGateChart

structure LiveGeometry {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ} {j:PhysicalFiniteHeightLayer φ hφ}
    (w:MacroFlankGateChart j) (Φ:ℝ→ℝ) (h T J:ℝ) (sides:Bool→ℝ→ℝ) : Prop where
  time_pos : 0<w.start
  duration : w.start≤w.stop ∧ w.stop-w.start≤T
  path_lip : LipschitzOnWith ⟨max w.V 0,le_max_right ..⟩ (fun τ=>w.Y (τ-w.s)) (Icc w.start w.stop)
  travel : ∀ τ∈Icc w.start w.stop,|w.Y (τ-w.s)-w.Y (w.start-w.s)|≤w.V*(τ-w.start)
  fixed_box : ∀ τ∈Icc w.start w.stop,w.pre<w.lab τ-2*w.rad ∧ w.lab τ+2*w.rad<w.post
  source_room : ∀ τ∈Icc w.start w.stop,Icc (w.Y (τ-w.s)-3*w.rad) (w.Y (τ-w.s)+3*w.rad)⊆
    Icc (j.u+9*h*w.V) (j.v-9*h*w.V)
  velocity : ∀ τ∈Icc w.start w.stop,∀ x,|x-w.lab τ|≤2*w.rad → |physicalKSHeightSlope φ hφ τ x-j.speed|≤w.V
  gradient : ∀ τ∈Icc w.start w.stop,∀ x,|x-w.lab τ|≤2*w.rad →
    |deriv (physicalKSHeightSlope φ hφ τ) x|≤J*w.V^(4/3:ℝ)
  samples_lip : ∃ K:ℝ≥0,LipschitzOnWith K w.mid (Icc w.start w.stop) ∧
    LipschitzOnWith K w.A (Icc w.start w.stop) ∧ ∀ τ∈Icc w.start w.stop,|w.mid τ|≤w.V+|j.speed|
  mass : ∀ τ:ℝ,(∫ x in w.pre..w.post,(macroFlankShapeCutoff w.rad (w.lab τ) x)^2)≤4*w.rad
  amplitude : ∀ τ∈Icc w.start w.stop,|w.mid τ-j.speed|+|w.A τ|≤w.V ∧ max (w.floor/4) (w.A τ)≤w.V
  residual : ∀ τ∈Icc w.start w.stop,∀ ξ:ℝ,let a:=max (w.floor/4) (w.A τ);let k:=a^(1/3:ℝ)
    ∀ x,macroFlankShapeCutoff w.rad (w.lab τ) x≠0 →
    |physicalKSHeightSlope φ hφ τ x-(w.mid τ+a*Φ (k*(x-ξ)))|≤(2+31/25:ℝ)*w.V
  spike_eq : ∀ τ,let o:=j.speed*(τ-j.epoch)
    let η:=deepWingAsymmetricCutoff (8*h*w.V) (3*w.rad/5)
    let c:=j.u+9*h*w.V;let d:=j.v-9*h*w.V;let U:=physicalKSHeightSlope φ hφ τ
    (∀ side:Bool,let sign:ℝ:=if side then 1 else -1
      (∫ x in (c+o)..(d+o),η (sign*(x-o-w.Y (τ-w.s)))*(U x-(sides side τ+j.speed))^2)=
        macroFlankGateWing j w.Y (sides side) w.s w.V h w.rad sign τ) ∧
    w.spike h (sides false) (sides true) τ=macroFlankGateWing j w.Y (sides false) w.s w.V h w.rad (-1) τ+
      macroFlankGateWing j w.Y (sides true) w.s w.V h w.rad 1 τ

theorem live_geometry {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ} {j short:PhysicalFiniteHeightLayer φ hφ}
    {s last V h T rad E J L R l u:ℝ} {Φ:ℝ→ℝ} {Ct:ℝ}
    (F:RitzModeLedger.FrozenReference Φ Ct) (src:MacroFlankShortSource j short s last h V E (J*V^(4/3:ℝ)))
    (closed:MacroFlankClosedSlope short (J*V^(4/3:ℝ)))
    (v1:1≤V) (hp:0<h) (tp:0<T) (rp:0<rad) (big:1≤rad) (wide:40*h*V≤rad)
    (time:s+2*T=last) (Y:ℝ→ℝ) (side:Bool→ℝ→ℝ) (start:T≤l) (lu:l≤u) (stop:u≤2*T)
    (yl:∀ a∈Icc 0 (2*T),∀ b∈Icc 0 (2*T),|Y a-Y b|≤V*|a-b|)
    (real:∀ q∈Icc l u,(j.u+(5*h+q)*V<L-V*q ∧ R+V*q<j.v-(5*h+q)*V) ∧
      (L≤Y q-4*rad-2*h*V-V*q ∧ Y q+4*rad+2*h*V+V*q≤R)) :
    LiveGeometry (⟨Y,s,l,u,V,rad,rp⟩:MacroFlankGateChart j) Φ h T J side := by
  let w:MacroFlankGateChart j:=⟨Y,s,l,u,V,rad,rp⟩
  let Z:=fun τ=>Y (τ-s)
  have vp:=zero_lt_one.trans_le v1
  have ab:w.start≤w.stop:=add_le_add_right lu s
  have ap:0<w.start:=by have ks:=src.positive;rw [src.first] at ks;change 0<s+l;linarith
  have dur:w.stop-w.start≤T:=by change s+u-(s+l)≤T;linarith
  have rel (τ:ℝ) (ht:τ∈Icc w.start w.stop):τ-s∈Icc l u:=by
    change s+l≤τ ∧ τ≤s+u at ht;constructor <;> linarith only [ht.1,ht.2]
  have full (τ:ℝ) (ht:τ∈Icc w.start w.stop):τ-s∈Icc 0 (2*T):=⟨tp.le.trans (start.trans (rel τ ht).1),(rel τ ht).2.trans stop⟩
  have tz (τ:ℝ) (ht:τ∈Icc w.start w.stop):τ∈Icc short.a short.b:=by
    rw [src.first,src.last];change s+l≤τ ∧ τ≤s+u at ht
    constructor <;> linarith [ht.1,ht.2]
  have zl:LipschitzOnWith ⟨V,vp.le⟩ Z (Icc w.start w.stop):=by
    apply LipschitzOnWith.of_dist_le_mul;intro τ hτ υ hυ
    change |Y (τ-s)-Y (υ-s)|≤V*|τ-υ|
    simpa only [sub_sub_sub_cancel_right] using yl _ (full τ hτ) _ (full υ hυ)
  have travel (τ:ℝ) (ht:τ∈Icc w.start w.stop):|Z τ-Z w.start|≤V*(τ-w.start):=by
    have H:=zl.dist_le_mul τ ht w.start ⟨le_rfl,ab⟩
    change |Z τ-Z w.start|≤V*|τ-w.start| at H
    rwa [abs_of_nonneg (sub_nonneg.mpr ht.1)] at H
  have out (q:ℝ) (hq:2< |q|):hLUnitBump q=0:=hLUnitBump.zero_of_le_dist (by change 2≤dist q 0;simpa only [Real.dist_eq,sub_zero] using hq.le)
  have fixed:=separated_scale_receiver_clock_box (drift:=j.speed) (epoch:=j.epoch) rp vp.le Z travel (hLUnitBump:ℝ→ℝ) out
  have room (τ:ℝ) (ht:τ∈Icc w.start w.stop):Icc (Z τ-3*rad) (Z τ+3*rad)⊆Icc (j.u+9*h*V) (j.v-9*h*V):=by
    let q:=τ-s
    obtain ⟨⟨ll,rr⟩,⟨yl,yr⟩⟩:=real q (rel τ ht)
    have qV:=mul_nonneg (full τ ht).1 vp.le
    intro x hx
    change Y q-3*rad≤x ∧ x≤Y q+3*rad at hx
    constructor <;> nlinarith only [ll,rr,yl,yr,hx.1,hx.2,qV,wide,mul_pos hp vp]
  have xy (τ:ℝ) (ht:τ∈Icc w.start w.stop) (x:ℝ) (hx:|x-w.lab τ|≤2*rad):
      x-j.speed*(τ-j.epoch)∈Icc short.u short.v:=by
    obtain ⟨lo,hi⟩:=abs_le.mp hx
    change -(2*rad)≤x-(Z τ+j.speed*(τ-j.epoch)) at lo
    change x-(Z τ+j.speed*(τ-j.epoch))≤2*rad at hi
    have mem:=room τ ht (show x-j.speed*(τ-j.epoch)∈Icc (Z τ-3*rad) (Z τ+3*rad) from
      ⟨by linarith,by linarith⟩)
    rw [src.lower,src.upper];constructor <;> nlinarith only [mem.1,mem.2,mul_pos hp vp]
  have vel (τ:ℝ) (ht:τ∈Icc w.start w.stop) (x:ℝ) (hx:|x-w.lab τ|≤2*rad):
      |physicalKSHeightSlope φ hφ τ x-j.speed|≤V:=by
    have H:=src.cap τ (tz τ ht) _ (xy τ ht x hx)
    simpa only [physicalKSGalileanVelocity,src.speed,src.epoch,sub_add_cancel] using H
  have grad (τ:ℝ) (ht:τ∈Icc w.start w.stop) (x:ℝ) (hx:|x-w.lab τ|≤2*rad):
      |deriv (physicalKSHeightSlope φ hφ τ) x|≤J*V^(4/3:ℝ):=by
    have H:=closed τ (tz τ ht) _ (xy τ ht x hx)
    simpa only [src.speed,src.epoch,sub_add_cancel] using H
  have lip:=macro_flank_center_jump_window_lip (φ:=φ) (hφ:=hφ) (p:=j.speed) (epoch:=j.epoch) ap ab rp big v1 Z zl vel
  have floorp:0<w.floor:=by change 0<V^(1-1/1000000:ℝ)/16;positivity
  have small:w.floor≤V:=by
    have e:=Real.rpow_le_rpow_of_exponent_le v1 (show (1-1/1000000:ℝ)≤1 by norm_num)
    rw [Real.rpow_one] at e;change V^(1-1/1000000:ℝ)/16≤V;linarith
  have initial (τ:ℝ) (ht:τ∈Icc w.start w.stop):=
    separated_scale_receiver_live_initial (a₀:=w.floor) src (tz τ ht) vp.le rp floorp small
      (y:=Z τ) (by
        have g:=room τ ht (show Z τ-2*rad∈Icc (Z τ-3*rad) (Z τ+3*rad) from ⟨by linarith,by linarith⟩)
        nlinarith only [g.1,mul_pos hp vp])
      (by
        have g:=room τ ht (show Z τ+2*rad∈Icc (Z τ-3*rad) (Z τ+3*rad) from ⟨by linarith,by linarith⟩)
        nlinarith only [g.2,mul_pos hp vp]) F
  refine ⟨ap,⟨ab,dur⟩,?_,travel,fun τ ht=>⟨(fixed τ ht).1,(fixed τ ht).2.1⟩,room,vel,grad,lip,?_,fun τ ht=>⟨(initial τ ht).1,(initial τ ht).2.1⟩,?_,?_⟩
  · simpa only [w,max_eq_left vp.le] using zl
  · intro τ
    have m:=separated_scale_receiver_clock_width (z:=w.lab τ) rp (w.box lu vp.le) (hLUnitBump:ℝ→ℝ)
      (show ContDiff ℝ 1 (hLUnitBump:ℝ→ℝ) from hLUnitBump.contDiff).continuous (fun _=>⟨hLUnitBump.nonneg,hLUnitBump.le_one⟩) out
    simpa only [macroFlankShapeCutoff,div_eq_inv_mul] using m
  · intro τ ht ξ a k x on
    have aa:0<a:=(by positivity : 0<w.floor/4).trans_le (le_max_left ..)
    have cube:k^3=a:=by dsimp only [k];rw [←Real.rpow_natCast,←Real.rpow_mul aa.le];norm_num
    have H:|(physicalKSHeightSlope φ hφ τ x)-(w.mid τ+k^3*Φ (k*(x-ξ)))|≤(2+31/25:ℝ)*V:=(initial τ ht).2.2 ξ |>.1 x on
    rwa [cube] at H
  · intro τ o η c d U
    refine ⟨?_,rfl⟩
    intro side' sign
    exact actual_deep_wing_physical_variance_eq_galilean φ hφ j.speed j.epoch τ c d (side side' τ) (fun x=>η (sign*(x-Z τ)))

theorem LiveGeometry.path_lip_of_nonneg {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ} {j:PhysicalFiniteHeightLayer φ hφ}
    {w:MacroFlankGateChart j} {Φ:ℝ→ℝ} {h T J:ℝ} {sides:Bool→ℝ→ℝ} (g:LiveGeometry w Φ h T J sides) (vp:0≤w.V):
    LipschitzOnWith ⟨w.V,vp⟩ (fun τ=>w.Y (τ-w.s)) (Icc w.start w.stop):=by
  simpa only [max_eq_left vp] using g.path_lip

end KS.Stability.MacroFlankGateChart
