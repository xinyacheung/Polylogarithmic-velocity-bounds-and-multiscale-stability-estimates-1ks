import KS.Stability.SeparatedScales.ForwardPhaseChartSlice
import KS.Stability.SeparatedScales.ForwardPhaseNativeChartBudget
import KS.Stability.Flanks.JumpLiveGeometry
import KS.Stability.Flanks.ChartPaidDerivative
import KS.Stability.SeparatedScales.ReceiverLivePrice
import KS.Stability.DeepWings.ActualWindowParameterPair
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability.ForwardPhase
open RitzModeLedger
theorem physical_live_price {Φ:ℝ→ℝ} {Ct C B₀ B J Bg Bcost:ℝ}
    (F:FrozenReference Φ Ct) (bp:0≤Bcost) (bg:0≤Bg) (box:PhysicalShapeBox Φ C)
    (cost:PhysicalLowOrderCosts Φ J (19/200) Bcost):
    ∃ f g:ℝ,0≤f ∧ 0≤g ∧ SeparatedLivePrice Φ B₀ B J Bg f g (19/200):=by
  obtain ⟨P,pp,pay⟩:=macro_flank_transport_window macroFlankKernelCap_nonneg (by norm_num : (0:ℝ)≤31/25)
    (fun y=>(Complex.abs_re_le_norm _).trans (SchwartzMap.norm_le_seminorm ℝ unitFlankKernel y))
  obtain ⟨Bker,bkp,bker⟩:=actual_deep_wing_macro_derivative_kernel_cap
  let dN:=fun n:ℕ=>∫ y,|(schwartzDerivative n unitFlankKernel y).re|
  let Cl:=2*(2*((dN 4+dN 5)+(dN 2+dN 3)+(dN 1+dN 2)))
  let Cq:=Bker/2
  let amp:ℝ:=2+31/25
  let f:ℝ:=(2*4)*Bg+(102*Cl)^2
  let g:ℝ:=(2*4)*(2+12*macroFlankKernelCap)+102*Cq*(amp*4)
  let K:=(5*C*rankMoment Φ)^2/4
  have Kp:0≤K:=by dsimp only [K];positivity
  have fq:0≤f:=by dsimp only [f];positivity
  have gq:0≤g:=by have e:=macroFlankKernelCap_nonneg;dsimp only [g,Cq,amp];positivity
  refine ⟨K+Bcost+P*(12*36^2)+f,P+g,by positivity,by positivity,?_⟩
  filter_upwards [pay,macro_flank_short_window_scales,eventually_ge_atTop (1:ℝ)] with V pay scale v1
  intro h T rad φ hφ D α D1 p last lastIn X Xnear j s short closed src rp Y l u sides w start lu stop yl _marker _variance real platforms comp ξ sel
  have vp:=zero_lt_one.trans_le v1
  have hp:0<h:=(scheduled_rad_power v1).1
  have tp:0<T:=by dsimp only [T];positivity
  have now:s+2*T=last:=by dsimp only [s];ring
  obtain ⟨one,wide⟩:=scale
  have r1:1≤rad:=by linarith only [one,wide]
  have rv:rad≤V:=(macro_flank_physical_rad_small v1).trans ((Real.rpow_le_rpow_of_exponent_le v1 (by norm_num:(1/2:ℝ)≤1)).trans_eq (Real.rpow_one V))
  have geo:=MacroFlankGateChart.live_geometry F src closed v1 hp tp rp r1 wide now Y sides start lu stop yl
    (fun q hq=>⟨(real q hq).1,(real q hq).2.1⟩)
  have path:LipschitzOnWith ⟨V,vp.le⟩ (fun t=>Y (t-s)) (Icc w.start w.stop):=by
    simpa only [max_eq_left vp.le] using geo.path_lip
  let c:=j.u+9*h*V
  let d:=j.v-9*h*V
  have span:c≤d:=by
    have H:=geo.source_room w.start ⟨le_rfl,geo.duration.1⟩ (show Y (w.start-s)∈Icc (Y (w.start-s)-3*rad) (Y (w.start-s)+3*rad) by constructor <;> linarith)
    exact H.1.trans H.2
  have vel (t:ℝ) (ht:t∈Icc w.start w.stop) (x:ℝ) (hx:x∈Icc c d):
      |physicalKSGalileanVelocity φ hφ j.speed j.epoch t x|≤V:=by
    have H:=src.cap t (show t∈Icc short.a short.b by rw [src.first,src.last,←now];change s+l≤t ∧ t≤s+u at ht;constructor <;> linarith [ht.1,ht.2])
      x (show x∈Icc short.u short.v by rw [src.lower,src.upper];change j.u+9*h*V≤x ∧ x≤j.v-9*h*V at hx;constructor <;> nlinarith only [hx.1,hx.2,mul_pos hp vp])
    simpa only [src.speed,src.epoch] using H
  have wings (b:Bool):=macro_flank_gate_wing_of_platform lu (platforms b).2.1
  let W:=B*T*rad*V^(2-2/24000:ℝ)
  let z:=fun t=>Y (t-s)
  let η:=deepWingAsymmetricCutoff (8*h*V) (3*rad/5)
  let v:=physicalKSGalileanVelocity φ hφ j.speed j.epoch
  let qL:=fun t=>∫ x in c..d,η (-(x-z t))*(v t x-sides false t)^2
  let qR:=fun t=>∫ x in c..d,η (x-z t)*(v t x-sides true t)^2
  have leftEq:macroFlankGateWing j Y (sides false) s V h rad (-1)=qL:=by funext t;simp only [macroFlankGateWing,neg_one_mul,qL,c,d,z,v,η]
  have rightEq:macroFlankGateWing j Y (sides true) s V h rad 1=qR:=by funext t;simp only [macroFlankGateWing,one_mul,qR,c,d,z,v,η]
  have spike (t:ℝ):w.spike h (sides false) (sides true) t=qL t+qR t:=by
    change macroFlankGateWing _ _ _ _ _ _ _ _ _+macroFlankGateWing _ _ _ _ _ _ _ _ _=_;rw [leftEq,rightEq]
  have Tpay:=pay (p:=j.speed) (epoch:=j.epoch) (l:=w.pre) (r:=w.post) (W:=W)
    geo.duration.1 geo.time_pos geo.duration.2 hp one vp.le rp wide span (w.box lu vp.le) z (sides false) (sides true) path geo.source_room
    Φ F.regular.continuous F.amplitude F.far
    (by change IntervalIntegrable qL volume w.start w.stop;rw [←leftEq];exact (wings false).1)
    (by change IntervalIntegrable qR volume w.start w.stop;rw [←rightEq];exact (wings true).1)
    (by change (∫ t in w.start..w.stop,qL t)≤W;rw [←leftEq];exact (wings false).2.trans_le (platforms false).2.2)
    (by change (∫ t in w.start..w.stop,qR t)≤W;rw [←rightEq];exact (wings true).2.trans_le (platforms true).2.2) vel
  have pair:=actual_deep_wing_window_measured_parameter_pair src hp tp v1 r1 wide now start lu stop Y yl real bkp bker
    (sides false) (sides true) (fun t ht=>⟨(platforms false).1.2 t ht,by simpa using (platforms true).1.2 t ht⟩)
    (fun t ht=>⟨(platforms false).2.1.1 t ht,(platforms true).2.1.1 t ht⟩)
  have param:=native_chart_budget (Cl:=Cl) (Cq:=Cq) w v1 lu hp wide rfl (by dsimp only [Cq];positivity)
    (by norm_num : (0:ℝ)≤4) (by norm_num : (0:ℝ)≤2+31/25) geo.time_pos span Φ ξ (sides false) (sides true)
    F.regular.continuous sel comp (fun t _=>geo.mass t)
    (fun t ht x _ ha=>geo.residual t ht (ξ t) x ha)
    (pair.mono (fun t H ht=>by
      have A:=H ht
      change _≤Cl*V*(2*V^(1-1/24000:ℝ))/rad+Bker/(2*rad^2)*w.spike h (sides false) (sides true) t at A
      calc _ ≤ _ := A
           _ = _ := by
             change _=Cl*V*(2*V^(1-1/24000:ℝ))/rad+(Bker/2)/rad^2*w.spike h (sides false) (sides true) t
             field_simp [rp.ne']))
  obtain ⟨Ka,_,jump,_⟩:=geo.samples_lip
  apply w.paid_derivative (δ:=19/200) F v1 r1 hp wide geo.time_pos lu path Ka jump geo.velocity ξ sel
  filter_upwards [Tpay.2.2.2,param,ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (Measure.ae_ne (volume:Measure ℝ) w.stop)] with t tr Pfee ht ne
  intro live
  have H:=Ioc_subset_Icc_self ht
  have int:t∈Ioo w.start w.stop:=⟨ht.1,lt_of_le_of_ne ht.2 ne⟩
  have floorp:0<w.floor:=by change 0<V^_/16;positivity
  have ap:0<w.A t:=by linarith
  let k:=(w.A t)^(1/3:ℝ)
  have kp:0<k:=Real.rpow_pos_of_pos ap _
  have eq:k^3=w.A t:=by dsimp only [k];rw [←Real.rpow_natCast,←Real.rpow_mul ap.le];norm_num
  have high:V^(1-1/1000000:ℝ)/32≤k^3:=by rw [eq];change V^(1-1/1000000:ℝ)/16/2<w.A t at live;linarith
  have T₁:=tr (ξ t) k kp high eq.symm (sel.2.2.2 t int live).2
  have T₀:=Tpay.2.1 t H
  let core:ℝ:=(12*36^2)*rad*(V^(1-1/24000:ℝ))^2
  change 0≤P*(V/rad)*(qL t+qR t+core) at T₀
  rw [←spike] at T₀
  let ψ:=macroFlankShapeCutoff rad (w.lab t)
  let U:=physicalKSHeightSlope φ hφ t
  let S:=fun x=>w.mid t+w.A t*Φ (k*(x-ξ t))
  change (∫ x in w.pre..w.post,deriv (fun y=>(ψ y)^2) x*(U x-(w.mid t+k^3*Φ (k*(x-ξ t))))^2*
      (((w.mid t+k^3*Φ (k*(x-ξ t)))-deriv w.lab t)/2+(U x-(w.mid t+k^3*Φ (k*(x-ξ t))))/3))≤
      P*(V/rad)*(qL t+qR t+core) at T₁
  rw [eq,←spike] at T₁
  have R:=physical_chart_slice (P:=P) (f:=f) (g:=g) w F bp box cost v1 pp (geo.time_pos.trans ht.1) rfl rfl rv
    (sides false) (sides true) ξ sel int live (geo.fixed_box t H).1.le (geo.fixed_box t H).2.le
    (geo.velocity t H) (fun x _ hx=>geo.gradient t H x hx) T₀ T₁ (Pfee int live)
  refine ⟨_,?_,R.2⟩
  rw [show (19/200:ℝ)+19/200=19/100 by norm_num];exact R.1
theorem physical_live_price_supplier {Φ:ℝ→ℝ} {Ct C:ℝ} (F:FrozenReference Φ Ct) (box:PhysicalShapeBox Φ C):
    ∀ B₀ B J Bg:ℝ,1≤B₀ → 1≤B → 1≤J → 1≤Bg → ∃ f g:ℝ,0≤f ∧ 0≤g ∧
      SeparatedLivePrice Φ B₀ B J Bg f g (19/200):=by
  intro B₀ B J Bg _ _ Jp Bgp
  obtain ⟨Bcost,bp,cost⟩:=low_order_at_root F (zero_le_one.trans Jp) (by norm_num : (0:ℝ)<19/200)
  exact physical_live_price F bp (zero_le_one.trans Bgp) box cost
end KS.Stability.ForwardPhase
