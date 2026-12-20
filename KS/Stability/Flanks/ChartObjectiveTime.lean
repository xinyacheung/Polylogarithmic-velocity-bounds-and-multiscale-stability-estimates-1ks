import KS.Stability.Flanks.CenterWindowLip
import KS.Stability.Flanks.CutoffTimeFields
import KS.Stability.Flanks.JumpChart
import KS.Stability.DeepWings.ActualRealObjectiveLip
import KS.Stability.DeepWings.ActualGatedScaleLipschitz
import KS.Stability.DeepWings.ActualPhaseLipschitz
open Set MeasureTheory Filter SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability.MacroFlankGateChart

/-- All translated physical objectives on this real fixed box are
uniformly time-Lipschitz in the phase parameter. Consequently the
floored energy used during turn-on is absolutely continuous. -/
theorem objective_time_fields {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {j : PhysicalFiniteHeightLayer φ hφ} (w : MacroFlankGateChart j)
    {Φ : ℝ→ℝ} {Ct h : ℝ} (f : RitzModeLedger.FrozenReference Φ Ct)
    (v1 : 1≤w.V) (big : 1≤w.rad) (hp : 0<h) (wide : 40*h*w.V≤w.rad)
    (ap : 0<w.start) (lu : w.l≤w.u)
    (lip : LipschitzOnWith ⟨w.V,zero_le_one.trans v1⟩ (fun t=>w.Y (t-w.s)) (Icc w.start w.stop))
    (Ka : ℝ≥0) (jump : LipschitzOnWith Ka w.A (Icc w.start w.stop))
    (cap : ∀ t∈Icc w.start w.stop,∀ x,|x-w.lab t|≤2*w.rad → |physicalKSHeightSlope φ hφ t x-j.speed|≤w.V) :
    let aRef:=fun t=>max (w.floor/4) (w.A t)
    let k:=fun t=>(aRef t)^(1/3:ℝ)
    let χ:=fun t x=>(macroFlankShapeCutoff w.rad (w.lab t) x)^2
    let F:=fun q t x=>χ t x*(physicalKSHeightSlope φ hφ t x-(w.mid t+aRef t*Φ (k t*(x-q))))^2/2
    (∃ Ks Kw : ℝ≥0,(∀ q x,x∈Icc w.pre w.post → LipschitzOnWith Ks (fun t=>F q t x) (Icc w.start w.stop)) ∧
      (∀ q,LipschitzOnWith Kw (w.objective Φ q) (Icc w.start w.stop))) ∧
    AbsolutelyContinuousOnInterval (w.energy Φ) w.start w.stop := by
  intro aRef k χ F
  have ab : w.start≤w.stop:=by dsimp only [start,stop];linarith
  have vp:=zero_lt_one.trans_le v1
  have box:=w.box lu vp.le
  let z:=fun t=>w.Y (t-w.s)
  have kp0 : 0<w.floor:=by dsimp only [floor];positivity
  have floorV : w.floor≤w.V:=by
    have H:=Real.rpow_le_rpow_of_exponent_le v1 (by norm_num : (1-1/1000000:ℝ)≤1)
    rw [Real.rpow_one] at H;dsimp only [floor];linarith
  have Acap (t : ℝ) (ht:t∈Icc w.start w.stop) : w.A t≤w.V:=(le_abs_self _).trans
    (macro_flank_physical_center_caps (φ:=φ) (hφ:=hφ) (ap.trans_le ht.1) w.rp (cap t ht)).2.1
  obtain ⟨Km,ml,mc⟩:=macro_flank_center_window_lip (φ:=φ) (hφ:=hφ) ap ab w.rp big v1 z lip cap
  obtain ⟨Kk,kl⟩:=actual_deep_wing_gate_scale_lipschitz kp0 floorV w.A Ka jump Acap
  obtain ⟨_,kpos,_,_⟩:=actual_deep_wing_gate_amplitude_floor kp0 floorV w.A Ka jump Acap
  let Kz:ℝ≥0:=⟨w.V+|j.speed|,add_nonneg vp.le (abs_nonneg _)⟩
  have zL : LipschitzOnWith Kz w.lab (Icc w.start w.stop):=by
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht u hu
    have H:=lip.dist_le_mul t ht u hu
    change |z t-z u|≤w.V*|t-u| at H
    change |z t+j.speed*(t-j.epoch)-(z u+j.speed*(u-j.epoch))|≤(w.V+|j.speed|)*|t-u|
    rw [show z t+j.speed*(t-j.epoch)-(z u+j.speed*(u-j.epoch))=(z t-z u)+j.speed*(t-u) by ring]
    have h₁:=abs_add_le (z t-z u) (j.speed*(t-u))
    rw [abs_mul] at h₁;linarith only [H,h₁]
  obtain ⟨⟨Kχ,χL⟩,χc,χb,_,_⟩:=macro_flank_cutoff_time_fields w.rp hp vp wide w.lab Kz zL
  have tail : ∀ y,|deriv Φ y|≤100*Real.exp (-(1/3:ℝ)*|y|):=fun y=>by simpa only [iteratedDeriv_one] using f.jets y 1 (by decide) (by decide)
  have coef:=actual_deep_wing_amplitude_coefficient_of_tail Φ (by norm_num : 0<(1/3:ℝ)) (by norm_num) f.amplitude tail
  have boundK (t : ℝ) (ht:t∈Icc w.start w.stop) : k t∈Icc (0:ℝ) (w.V^(1/3:ℝ)):=by
    refine ⟨(kpos t).2.1.le,Real.rpow_le_rpow (kpos t).1.le ?_ (by norm_num)⟩
    exact max_le (by linarith only [floorV,kp0]) (Acap t ht)
  obtain ⟨Ks,Kw,sl,wl⟩:=actual_deep_wing_real_objective_lipschitz φ hφ ap ab box (Real.rpow_nonneg vp.le (1/3:ℝ)) (add_nonneg vp.le (abs_nonneg j.speed))
    (by norm_num : 0≤(31/25:ℝ)) (by norm_num : 0≤(31/25:ℝ)+100/(3*(1/3:ℝ))) w.mid k Φ χ (f.regular.of_le (by decide))
    Km Kk Kχ ml kl (fun x _=>χL x) (fun t _=>(χc t).continuousOn) (fun t _ x _=>χb t x) mc boundK f.amplitude coef
  have cube (t : ℝ) : k t^3=aRef t:=(kpos t).2.2
  simp only [cube] at sl wl
  refine ⟨⟨Ks,Kw,sl,wl⟩,?_⟩
  let S:=fun q t x=>w.mid t+aRef t*Φ (k t*(x-q))
  have below (t : ℝ) (_:t∈Icc w.start w.stop) : BddBelow (range (fun q=>w.objective Φ q t)):=by
    refine ⟨0,?_⟩;rintro _ ⟨q,rfl⟩
    exact intervalIntegral.integral_nonneg box (fun x _=>by positivity)
  have L:=actual_deep_wing_phase_inf_lipschitz φ hφ w.start w.stop w.pre w.post Kw χ S below wl
  exact (show LipschitzOnWith Kw (w.energy Φ) (uIcc w.start w.stop) by rwa [uIcc_of_le ab]).absolutelyContinuousOnInterval
end KS.Stability.MacroFlankGateChart
