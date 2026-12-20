import KS.Stability.Flanks.JumpChart
import KS.Stability.SeparatedScales.ReceiverScheduledSelection
import KS.Stability.SeparatedScales.ReceiverLiveInitial
import KS.Stability.Flanks.ChartObjectiveTime
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal
namespace KS.Stability
namespace MacroFlankGateChart
variable {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ} {j:PhysicalFiniteHeightLayer φ hφ}

def Selected (w:MacroFlankGateChart j) (Φ ξ:ℝ→ℝ):Prop:=
  Measurable ξ ∧ (∀ τ,ξ τ∈Icc w.pre w.post) ∧ IntervalIntegrable (w.curvature Φ ξ) volume w.start w.stop ∧
  ∀ τ∈Ioo w.start w.stop,w.floor/2<w.A τ → w.energy Φ τ=w.objective Φ (ξ τ) τ ∧ |ξ τ-w.lab τ|≤w.rad/2

theorem selected_windows :
    ∀ᶠ V:ℝ in atTop,let h:=(V^(-(1/3:ℝ)))^4*V^(3/4:ℝ)
    let T:=h*V^(1/6000:ℝ);let W:=h*V*V^(1/12000:ℝ)
    ∀ {Φ Ct} (_F:RitzModeLedger.FrozenReference Φ Ct) {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ} {D α:ℝ}
    (p:HLProtectedReceiver φ hφ V D α),1≤D → ∀ {t X:ℝ},t∈Icc p.start p.finish → |X-p.center t|≤3*p.width →
    let s:=t-2*T;let j:=p.layer
    ∀ {short:PhysicalFiniteHeightLayer φ hφ} {l u E K:ℝ},MacroFlankShortSource j short s t h V E K →
    ∀ rp:0<W,∀ Y:ℝ→ℝ,T≤l → l≤u → u≤2*T →
    (∀ a∈Icc 0 (2*T),∀ b∈Icc 0 (2*T),|Y a-Y b|≤V*|a-b|) →
    (∀ q∈Icc l u,(j.u+(5*h+q)*V<j.u+2*j.age*V-V*q ∧ j.v-2*j.age*V+V*q<j.v-(5*h+q)*V) ∧
      (j.u+2*j.age*V≤Y q-4*W-2*h*V-V*q ∧ Y q+4*W+2*h*V+V*q≤j.v-2*j.age*V) ∧
      MacroFlankRealWingOscillation j (s+q) (Y q) V h W) →
    let w:MacroFlankGateChart j:=⟨Y,s,l,u,V,W,rp⟩
    j.u+9*h*V≤j.v-9*h*V ∧ w.energy Φ w.start≤2*(2+31/25:ℝ)^2*(V^2*W) ∧ (∃ ξ,w.Selected Φ ξ) ∧
      (∀ K:NNReal,LipschitzOnWith K w.A (Icc w.start w.stop) → AbsolutelyContinuousOnInterval (w.energy Φ) w.start w.stop) := by
  filter_upwards [separated_scale_receiver_scheduled_selection,macro_flank_short_window_scales,eventually_ge_atTop (1:ℝ)] with V selected sizes v1
  intro h T W Φ Ct F φ hφ D α p d1 t X ht hx s j short l u E K src rp Y start lu stop lip real w
  have vp:=zero_lt_one.trans_le v1
  have hp:0<h:=by dsimp only [h];positivity
  have tp:0<T:=by dsimp only [T];positivity
  have a0:0<w.floor:=by change 0<V^(1-1/1000000:ℝ)/16;positivity
  let a:=s+l;let b:=s+u
  have ab:a≤b:=by dsimp only [a,b];linarith
  let Z:=fun τ=>Y (τ-s)
  have inside {τ:ℝ} (hτ:τ∈Icc a b):τ-s∈Icc l u:=
    ⟨by dsimp only [a] at hτ;linarith [hτ.1],by dsimp only [b] at hτ;linarith [hτ.2]⟩
  have full {q:ℝ} (hq:q∈Icc l u):q∈Icc 0 (2*T):=⟨tp.le.trans (start.trans hq.1),hq.2.trans stop⟩
  have Zlip:LipschitzOnWith ⟨V,vp.le⟩ Z (Icc a b):=by
    apply LipschitzOnWith.of_dist_le_mul;intro t ht t' ht'
    change |Y (t-s)-Y (t'-s)|≤V*|t-t'|
    simpa only [sub_sub_sub_cancel_right] using lip _ (full (inside ht)) _ (full (inside ht'))
  have line (τ:ℝ) (hh:τ∈Ioo a b):=
    real (τ-s) (inside (Ioo_subset_Icc_self hh))
  have A:=selected F p d1 ht hx (a:=a) (b:=b) (by dsimp only [a,s];linarith) ab (by dsimp only [b,s];linarith) rp Z Zlip.continuousOn
    (by intro τ hh;have H:=Zlip.dist_le_mul τ hh a ⟨le_rfl,ab⟩
        change |Z τ-Z a|≤V*|τ-a| at H
        rwa [abs_of_nonneg (sub_nonneg.mpr hh.1)] at H)
    (by intro τ hh;exact ⟨(line _ hh).2.1,by simpa only [add_sub_cancel] using (line _ hh).2.2⟩)
  obtain ⟨ξ,meas,bounded,ci,_,phase⟩:=A
  obtain ⟨⟨lwall,rwall⟩,⟨yl,yr⟩,_⟩:=real l ⟨le_rfl,lu⟩
  have lV:=mul_nonneg (tp.le.trans start) vp.le
  have wide:40*h*V≤W:=sizes.2
  have roomL:j.u≤Y l-2*W:=by nlinarith only [lwall,yl,lV,wide,mul_pos hp vp,rp]
  have roomR:Y l+2*W≤j.v:=by nlinarith only [rwall,yr,lV,wide,mul_pos hp vp,rp]
  have init:=separated_scale_receiver_live_initial (a₀:=w.floor) src
    (show a∈Icc short.a short.b by rw [src.first,src.last];change s-h≤s+l ∧ s+l≤t;dsimp only [s];constructor <;> linarith)
    vp.le rp a0 (show w.floor≤V by
      change V^(1-1/1000000:ℝ)/16≤V
      have ne:=Real.rpow_le_rpow_of_exponent_le v1 (show (1-1/1000000:ℝ)≤1 by norm_num)
      rw [Real.rpow_one] at ne;linarith) roomL roomR F
  have span:=w.box lu vp.le
  have below:BddBelow (range (fun q=>w.objective Φ q w.start)):=⟨0,fun _ ⟨q,hq⟩=>hq ▸ intervalIntegral.integral_nonneg span (fun x _=>by positivity)⟩
  have boxbudget:=(init.2.2 0).2 w.pre w.post span
  refine ⟨by nlinarith only [lwall,rwall,yl,yr,lV,wide,mul_pos hp vp],?_,⟨ξ,meas,bounded,ci,?_⟩,?_⟩
  · apply (csInf_le below (show w.objective Φ 0 w.start∈range (fun q=>w.objective Φ q w.start) from ⟨_,rfl⟩)).trans
    let amp:=max (w.floor/4) (w.A w.start)
    have pos:0<amp:=(by positivity : 0<w.floor/4).trans_le (le_max_left ..)
    have e:(amp^(1/3:ℝ))^3=amp:=by rw [←Real.rpow_natCast,←Real.rpow_mul pos.le];norm_num
    change w.objective Φ 0 w.start≤_
    have cmp: (∫ x in w.pre..w.post,(macroFlankShapeCutoff W (w.lab w.start) x)^2*
        (physicalKSHeightSlope φ hφ w.start x-(w.mid w.start+(amp^(1/3:ℝ))^3*Φ (amp^(1/3:ℝ)*(x-0))))^2/2)≤2*(2+31/25:ℝ)^2*V^2*W:=by
      simpa only [amp,MacroFlankGateChart.A,mid,lab,w,MacroFlankGateChart.start,add_sub_cancel_left] using boxbudget
    rw [e] at cmp
    exact cmp.trans_eq (by ring)
  · intro τ hτ active
    have e:max (w.floor/4) (w.A τ)=w.A τ:=max_eq_right (by linarith only [active,a0])
    have P:=phase τ hτ active
    constructor
    · simp only [energy,objective,e];exact P.1
    · exact P.2
  · intro K jump
    have big:1≤w.rad:=by change 1≤W; linarith only [sizes.1,wide]
    have ap:0<w.start:=by
      have hh:=src.positive;rw [src.first] at hh
      change 0<s+l;linarith
    apply (w.objective_time_fields F v1 big hp wide ap lu Zlip K jump ?_).2
    intro τ hτ z hz
    let q:=τ-s
    have ww:=real q (inside hτ)
    have qq:=mul_nonneg (tp.le.trans (start.trans (inside hτ).1)) vp.le
    have zz:=abs_le.mp hz
    change -(2*W)≤z-(Y q+j.speed*(τ-j.epoch)) ∧ z-(Y q+j.speed*(τ-j.epoch))≤2*W at zz
    have qx:z-j.speed*(τ-j.epoch)∈Icc short.u short.v:=by
      rw [src.lower,src.upper]
      constructor <;> nlinarith only [ww.1.1,ww.1.2,ww.2.1.1,ww.2.1.2,qq,zz.1,zz.2,wide,mul_pos hp vp]
    have vel:=src.cap τ (show τ∈Icc short.a short.b by
      rw [src.first,src.last];change s+l≤τ ∧ τ≤s+u at hτ
      constructor <;> dsimp only [s] at * <;> linarith only [tp,start,stop,hτ.1,hτ.2,hp]) _ qx
    simpa only [physicalKSGalileanVelocity,src.speed,src.epoch,sub_add_cancel] using vel

end MacroFlankGateChart
end KS.Stability
