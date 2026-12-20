import KS.Stability.Flanks.ChartBox
import KS.Stability.Flanks.PhaseContinuity
import KS.Stability.Flanks.FixedBoxOrthogonal
import KS.Stability.SeparatedScales.ForwardPhaseGateFee
import KS.Stability.DeepWings.ActualFrozenPhaseMeasuredJet
import KS.Stability.DeepWings.ActualMinimizedResidualPayment
open Set MeasureTheory Filter SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability.MacroFlankGateChart
open ForwardPhase

/-- At almost every positive-gate time in the real chart, the
actual minimized energy satisfies the KS differential inequality
for any *touching* phase and the same forward spectral payment. -/
theorem physical_differential {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {j : PhysicalFiniteHeightLayer φ hφ} (w : MacroFlankGateChart j)
    {Φ : ℝ→ℝ} {Ct h : ℝ} (f : RitzModeLedger.FrozenReference Φ Ct)
    (v1 : 1≤w.V) (big : 1≤w.rad) (hp : 0<h) (wide : 40*h*w.V≤w.rad)
    (ap : 0<w.start) (lu : w.l≤w.u)
    (lip : LipschitzOnWith ⟨w.V,zero_le_one.trans v1⟩ (fun t=>w.Y (t-w.s)) (Icc w.start w.stop))
    (Ka : ℝ≥0) (jump : LipschitzOnWith Ka w.A (Icc w.start w.stop))
    (cap : ∀ t∈Icc w.start w.stop,∀ x,|x-w.lab t|≤2*w.rad → |physicalKSHeightSlope φ hφ t x-j.speed|≤w.V) :
    ∀ᵐ t ∂volume.restrict (Ioc w.start w.stop),w.floor/2<w.A t → ∀ ξ κ rank : ℝ,
    let k:=(w.A t)^(1/3:ℝ)
    let ψ:=macroFlankShapeCutoff w.rad (w.lab t)
    let U:=physicalKSHeightSlope φ hφ t
    let S:=fun x=>w.mid t+(w.A t)*Φ (k*(x-ξ))
    let Y:=ψ*(U-S)
    let C:=∫ x in w.pre..w.post,(iteratedDeriv 2 Y x)^2
    w.energy Φ t=w.objective Φ ξ t →
    κ*C≤(∫ x in w.pre..w.post,(iteratedDeriv 2 Y x)^2+deriv S x*(Y x)^2/2)+rank →
    deriv (w.energy Φ) t+κ*C≤rawShapeFee ψ U S (w.mid t) ξ k (deriv w.mid t) (deriv w.A t) (deriv w.lab t) rank w.pre w.post Φ := by
  let a:=w.start
  let b:=w.stop
  let aRef:=fun t=>max (w.floor/4) (w.A t)
  let K:=fun t=>(aRef t)^(1/3:ℝ)
  let ψ:=fun t=>macroFlankShapeCutoff w.rad (w.lab t)
  let χ:=fun t x=>(ψ t x)^2
  let S:=fun q t x=>w.mid t+aRef t*Φ (K t*(x-q))
  let U:=physicalKSHeightSlope φ hφ
  let obj:=fun q t x=>χ t x*(U t x-S q t x)^2/2
  have ab : a≤b:=by dsimp only [a,b,start,stop];linarith
  have vp:=zero_lt_one.trans_le v1
  have box:=w.box lu vp.le
  let z:=fun t=>w.Y (t-w.s)
  have f0 : 0<w.floor:=by dsimp only [floor];positivity
  have fv : w.floor≤w.V:=by
    have H:=Real.rpow_le_rpow_of_exponent_le v1 (by norm_num : (1-1/1000000:ℝ)≤1)
    rw [Real.rpow_one] at H;dsimp only [floor];linarith
  have amax (t : ℝ) (ht:t∈Icc a b) : w.A t≤w.V:=(le_abs_self _).trans
    (macro_flank_physical_center_caps (φ:=φ) (hφ:=hφ) (ap.trans_le ht.1) w.rp (cap t ht)).2.1
  obtain ⟨Km,ml,_⟩:=macro_flank_center_window_lip (φ:=φ) (hφ:=hφ) ap ab w.rp big v1 z lip cap
  change LipschitzOnWith Km w.mid (Icc a b) at ml
  obtain ⟨Kk,kl⟩:=actual_deep_wing_gate_scale_lipschitz f0 fv w.A Ka jump amax
  obtain ⟨al,positive,_,near⟩:=actual_deep_wing_gate_amplitude_floor f0 fv w.A Ka jump amax
  have zL:=w.lab_lipschitz vp.le lip
  obtain ⟨_,_,_,ccut,dcut⟩:=macro_flank_cutoff_time_fields w.rp hp vp wide w.lab _ zL
  obtain ⟨⟨Ks,_,slic,_⟩,ac⟩:=w.objective_time_fields f v1 big hp wide ap lu lip Ka jump cap
  have diff {g : ℝ→ℝ} {L:ℝ≥0} (gl:LipschitzOnWith L g (Icc a b)) :
      ∀ᵐ t ∂volume.restrict (Ioc a b),t∈uIcc a b → DifferentiableAt ℝ g t:=
    ae_restrict_of_ae (show LipschitzOnWith L g (uIcc a b) by rwa [uIcc_of_le ab]).absolutelyContinuousOnInterval.ae_differentiableAt
  have cf : ContDiff ℝ 1 Φ:=f.regular.of_le (by decide)
  have jets (x : ℝ) : |deriv Φ x|≤100:=by
    have dx:=f.jets x 1 (by decide) (by decide)
    rw [iteratedDeriv_one] at dx
    have e:=Real.exp_le_one_iff.mpr (show -(1/3:ℝ)*|x|≤0 by nlinarith only [abs_nonneg x])
    linarith only [dx,e]
  have Fcont (q:ℝ) : ContinuousOn (Function.uncurry (obj q)) (Ioo a b ×ˢ Icc w.pre w.post):=
    macro_flank_frozen_objective_continuous (q:=q) ap w.mid aRef K Φ χ ml.continuousOn al.continuousOn kl.continuousOn cf.continuous ccut
  filter_upwards [diff ml,diff jump,diff zL,ae_restrict_of_ae ac.ae_differentiableAt,ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (Measure.ae_ne (volume:Measure ℝ) b)] with t dm da dz dE ht endp
  have H:=Ioc_subset_Icc_self ht
  have hi : t∈Ioo a b:=⟨ht.1,lt_of_le_of_ne ht.2 endp⟩
  have hu : t∈uIcc a b:=by rwa [uIcc_of_le ab]
  have tp:=ap.trans ht.1
  intro act q κ rank k test velocity ref Y C touch spec
  have active : aRef =ᶠ[𝓝 t] w.A:=near t hi act
  have vst : aRef t=w.A t:=active.self_of_nhds
  have kval : K t=k:=by dsimp only [K,k];rw [vst]
  have cube : k^3=w.A t:=by rw [←kval,←vst];exact (positive t).2.2
  have eqref : S q t=ref:=by funext x;dsimp only [S,ref];rw [vst,kval]
  have kp : 0<k:=kval ▸ (positive t).2.1
  let B:=amplitudeBasis Φ k q
  have bc : Continuous B:=by
    have c:Continuous (fun x:ℝ=>k*(x-q)):=continuous_const.mul (continuous_id.sub continuous_const)
    exact (cf.continuous.comp c).add ((c.mul ((cf.continuous_deriv (by decide)).comp c)).div_const _)
  have sc : ContDiff ℝ 4 (S q t):=contDiff_const.add (contDiff_const.mul ((f.regular.of_le (by decide : (4:ℕ∞ω)≤6)).comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))
  obtain ⟨_,_,shape⟩:=macro_flank_shape_cutoff
  have pc : ContDiff ℝ 4 (ψ t):=(shape w.rp hp vp wide (w.lab t)).1.of_le (by simp)
  have fix : χ t=(ψ t)*(ψ t):=funext (fun x=>pow_two _)
  obtain ⟨_,_,ends,off⟩:=w.fixed_box_fields lu vp.le lip t H
  have ds (x:ℝ) : HasDerivAt (fun s=>S q s x) (deriv w.mid t+deriv w.A t*B x) t:=by
    have da':HasDerivAt aRef (deriv w.A t) t:=(da hu).hasDerivAt.congr_of_eventuallyEq active
    have Q:=actual_deep_wing_frozen_phase_amplitude_time_jet (ξ:=q) (x:=x) Φ w.mid aRef (dm hu).hasDerivAt da' (positive t).1 (cf.differentiable (by decide) _)
    change HasDerivAt (fun s=>S q s x) (deriv w.mid t+deriv w.A t*amplitudeBasis Φ (K t) q x) t at Q
    rwa [kval] at Q
  have below (s:ℝ) (_:s∈Ioo a b) : BddBelow (range (fun q=>∫ x in w.pre..w.post,obj q s x)):=by
    refine ⟨0,?_⟩;rintro _ ⟨q,rfl⟩;exact intervalIntegral.integral_nonneg box (fun x _=>by dsimp only [obj,χ];positivity)
  have equal (u : ℝ) : (fun x=>w.mid t+k^3*Φ (k*(x-u)))=S u t:=by funext x;dsimp only [S];rw [kval,vst,cube]
  have touch₀ : sInf (range (fun q=>∫ x in w.pre..w.post,(ψ t x)^2*(velocity x-(w.mid t+k^3*Φ (k*(x-q))))^2/2))=
      ∫ x in w.pre..w.post,(ψ t x)^2*(velocity x-(w.mid t+k^3*Φ (k*(x-q))))^2/2:=by
    simpa only [energy,objective,ψ,K,aRef,velocity,k,cube,vst] using touch
  have orth:=macro_flank_fixed_box_orthogonal (φ:=φ) (hφ:=hφ) (ξ:=q) (m:=w.mid t) tp box kp
    (by norm_num : 0≤(31/25:ℝ)) (by norm_num : 0≤(100:ℝ)) Φ (ψ t) cf pc.continuous (fun x=>⟨f.amplitude x,jets x⟩) off touch₀
  have sp' : κ*(∫ x in w.pre..w.post,(iteratedDeriv 2 ((ψ t)*(U t-S q t)) x)^2)≤
      (∫ x in w.pre..w.post,(iteratedDeriv 2 ((ψ t)*(U t-S q t)) x)^2+deriv (S q t) x*(((ψ t)*(U t-S q t)) x)^2/2)+rank:=by rwa [eqref]
  have ort : (∫ x in w.pre..w.post,((ψ t)*(ψ t)) x*(U t x-S q t x)*deriv (S q t) x)=0:=by
    change (∫ x in w.pre..w.post,((ψ t) x)^2*(velocity x-(fun x=>w.mid t+k^3*Φ (k*(x-q))) x)*deriv (fun x=>w.mid t+k^3*Φ (k*(x-q))) x)=0 at orth
    rw [equal q] at orth
    simpa only [Pi.mul_apply,←pow_two] using orth
  have raw:=actual_deep_wing_minimized_residual_payment φ hφ ap box hi (ψ t) pc χ fix S q sc B bc
    (w.mid t) (deriv w.mid t) (deriv w.A t) (deriv w.lab t) κ rank Ks (fun x hx n _=>ends x hx n)
    (fun x _=>by rw [←fix];exact dcut t _ (dz hu).hasDerivAt x) (fun x _=>ds x) (Fcont q)
    (by simpa only [fix] using (macro_flank_frozen_source_continuous (φ:=φ) (hφ:=hφ) (speed:=deriv w.lab t) (dm:=deriv w.mid t) (da:=deriv w.A t) tp (ψ t) (S q t) B pc sc.continuous bc).continuousOn (s:=Icc w.pre w.post))
    (fun x hx=>(slic q x hx).mono Ioo_subset_Icc_self) below touch ort sp' (deriv (w.energy Φ) t) (dE hu).hasDerivAt
  dsimp only [rawShapeFee,C,Y]
  rw [←eqref]
  exact raw
end KS.Stability.MacroFlankGateChart
