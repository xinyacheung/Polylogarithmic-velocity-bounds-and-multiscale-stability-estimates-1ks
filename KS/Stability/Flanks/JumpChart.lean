import KS.Stability.Flanks.JumpGateFrozen
import KS.Stability.Flanks.GatePower
import KS.Stability.Flanks.PhysicalShapeClock
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal
namespace KS.Stability

structure MacroFlankGateChart {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ} (j:PhysicalFiniteHeightLayer φ hφ) where
  Y : ℝ→ℝ
  s : ℝ
  l : ℝ
  u : ℝ
  V : ℝ
  rad : ℝ
  rp : 0<rad

namespace MacroFlankGateChart
variable {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ} {j:PhysicalFiniteHeightLayer φ hφ}
variable (w:MacroFlankGateChart j)
def start:=w.s+w.l
def stop:=w.s+w.u
def lab (τ:ℝ):=w.Y (τ-w.s)+j.speed*(τ-j.epoch)
noncomputable def reach:=(w.V+|j.speed|)*(w.stop-w.start)+3*w.rad
noncomputable def pre:=w.lab w.start-w.reach
noncomputable def post:=w.lab w.start+w.reach
noncomputable def floor:=w.V^(1-1/1000000:ℝ)/16
noncomputable def A (τ:ℝ):=physicalTwoFlankHalfJump φ hφ w.rad w.rp τ (w.lab τ)
noncomputable def mid (τ:ℝ):=physicalTwoFlankCenter φ hφ w.rad w.rp τ (w.lab τ)
noncomputable def objective (Φ:ℝ→ℝ) (q τ:ℝ):ℝ:=
  let a:=max (w.floor/4) (w.A τ)
  let k:=a^(1/3:ℝ)
  ∫ x in w.pre..w.post,(macroFlankShapeCutoff w.rad (w.lab τ) x)^2*
    (physicalKSHeightSlope φ hφ τ x-(w.mid τ+a*Φ (k*(x-q))))^2/2
noncomputable def energy (Φ:ℝ→ℝ) (τ:ℝ):=sInf (range (fun q=>w.objective Φ q τ))
noncomputable def curvature (Φ ξ:ℝ→ℝ) (τ:ℝ):ℝ:=
  let a:=w.A τ
  let k:=a^(1/3:ℝ)
  let ref:=fun x=>w.mid τ+a*Φ (k*(x-ξ τ))
  let residual:=(macroFlankShapeCutoff w.rad (w.lab τ))*(physicalKSHeightSlope φ hφ τ-ref)
  ∫ x in w.pre..w.post,(iteratedDeriv 2 residual x)^2
noncomputable def gated (Φ ξ:ℝ→ℝ) (τ:ℝ):=
  macroFlankAmplitudeGate w.floor (w.A τ)*w.curvature Φ ξ τ
noncomputable def spike (h:ℝ) (mL mR:ℝ→ℝ) (τ:ℝ):=
  macroFlankGateWing j w.Y mL w.s w.V h w.rad (-1) τ+
  macroFlankGateWing j w.Y mR w.s w.V h w.rad 1 τ
noncomputable def price (h f g:ℝ) (mL mR:ℝ→ℝ) (τ:ℝ):=
  f*w.V^(3-2/24000:ℝ)+g*(w.V/w.rad)*w.spike h mL mR τ

theorem box (lu:w.l≤w.u) (vp:0≤w.V) : w.pre≤w.post:=by
  have t:w.start≤w.stop:=by simpa only [start,stop] using add_le_add_right lu w.s
  have r:0≤w.reach:=add_nonneg (mul_nonneg (add_nonneg vp (abs_nonneg _)) (sub_nonneg.mpr t)) (by linarith only [w.rp])
  dsimp only [pre,post];linarith

theorem local_balance (Φ ξ mL mR:ℝ→ℝ) {h T B H ν f g:ℝ}
    (V1:1≤w.V) (lu:w.l≤w.u) (fp:0≤f) (gp:0≤g)
    (comparison:MacroFlankGateComparison j Φ w.Y mL mR w.s w.l w.u w.V h T w.rad B H)
    (reg:∀ side:Bool, MacroFlankPlatformRegular j w.Y (if side then mR else mL) w.s w.l w.u w.V h w.rad (if side then 1 else -1))
    (cd:j.u+9*h*w.V≤j.v-9*h*w.V) (hp:0<h) (wide:40*h*w.V≤w.rad)
    (jump:LipschitzOnWith ⟨macroFlankJumpConstant*w.V^2/w.rad,div_nonneg (mul_nonneg macroFlankJumpConstant_nonneg (sq_nonneg _)) w.rp.le⟩ w.A (Icc w.start w.stop))
    (ac:AbsolutelyContinuousOnInterval (w.energy Φ) w.start w.stop)
    (ci:IntervalIntegrable (w.curvature Φ ξ) volume w.start w.stop)
    (pay:∀ᵐ τ ∂volume.restrict (Ioc w.start w.stop),w.floor/2<w.A τ →
      macroFlankAmplitudeGate w.floor (w.A τ)*(deriv (w.energy Φ) τ+ν*w.curvature Φ ξ τ)≤w.price h f g mL mR τ) :
    let J:=macroFlankGateMajorant j w.Y mL mR w.s w.V h w.rad B
    IntervalIntegrable (w.gated Φ ξ) volume w.start w.stop ∧
    ν*(∫ τ in w.start..w.stop,w.gated Φ ξ τ)≤w.energy Φ w.start+
      (∫ τ in w.start..w.stop,w.price h f g mL mR τ)+
      (2/w.floor)*(macroFlankJumpConstant*w.V^2/w.rad)*(∫ τ in w.start..w.stop,J τ) := by
  intro J
  have vp:=zero_lt_one.trans_le V1
  have a0:0<w.floor:=by unfold floor;positivity
  have ab:w.start≤w.stop:=add_le_add_right lu w.s
  have box:=w.box lu vp.le
  let K:NNReal:=⟨macroFlankJumpConstant*w.V^2/w.rad,div_nonneg (mul_nonneg macroFlankJumpConstant_nonneg (sq_nonneg _)) w.rp.le⟩
  have leg:=macro_flank_amplitude_gate a0 w.A K jump
  have gi:=ci.continuousOn_mul (by rw [uIcc_of_le ab]; exact leg.2.2.2.continuousOn)
  have ℓ:IntervalIntegrable (macroFlankGateWing j w.Y mL w.s w.V h w.rad (-1)) volume w.start w.stop:=
    (macro_flank_gate_wing_of_platform lu (reg false)).1
  have r:IntervalIntegrable (macroFlankGateWing j w.Y mR w.s w.V h w.rad 1) volume w.start w.stop:=
    (macro_flank_gate_wing_of_platform lu (reg true)).1
  have ei:IntervalIntegrable (w.price h f g mL mR) volume w.start w.stop:=
    intervalIntegrable_const.add ((ℓ.add r).const_mul _)
  have eta:=(deepWingAsymmetricCutoff_fields (ρ:=8*h*w.V) (W:=3*w.rad/5) (by positivity) (by have := w.rp; positivity) (by nlinarith only [wide,mul_pos hp vp])).2.1
  have nn (τ:ℝ):0≤w.price h f g mL mR τ:=by
    apply add_nonneg (mul_nonneg fp (Real.rpow_nonneg vp.le _))
    apply mul_nonneg (mul_nonneg gp (div_nonneg vp.le w.rp.le))
    apply add_nonneg <;> apply intervalIntegral.integral_nonneg cd <;> intro x hx <;> exact mul_nonneg (eta _).1 (sq_nonneg _)
  have pos (τ q:ℝ):0≤w.objective Φ q τ:=
    intervalIntegral.integral_nonneg box (fun x _=>by positivity)
  have below (τ:ℝ):BddBelow (range (fun q=>w.objective Φ q τ)):=⟨0,fun _ ⟨q,hq⟩=>hq ▸ pos τ q⟩
  have dom (τ:ℝ) (ht:τ∈Icc w.start w.stop) (on:w.floor/2<w.A τ) (_:w.A τ<w.floor):
      w.energy Φ τ≤J τ:=by
    have ap:0<w.A τ:=by linarith only [on,a0]
    let k:=(w.A τ)^(1/3:ℝ)
    have kp:0<k:=Real.rpow_pos_of_pos ap _
    have ke:k^3=w.A τ:=by rw [←Real.rpow_natCast,←Real.rpow_mul ap.le];norm_num
    have eq:max (w.floor/4) (w.A τ)=w.A τ:=max_eq_right (by linarith)
    apply (csInf_le (below τ) (show w.objective Φ (w.lab τ) τ∈range (fun q=>w.objective Φ q τ) from ⟨_,rfl⟩)).trans
    have cmp:=comparison.2.2.2 w.rp τ ht k kp ke.symm w.pre w.post box
    simpa only [objective,eq,ke,k,mid,lab,J] using cmp
  exact ⟨gi,macro_flank_weighted_transition_dissipation ab a0 w.A (w.energy Φ) (w.curvature Φ ξ)
    (w.price h f g mL mR) J K jump ac (fun τ _=>le_csInf (range_nonempty _) (fun _ ⟨q,hq⟩=>hq ▸ pos τ q))
    ci ei (Eventually.of_forall nn) comparison.1 comparison.2.1 dom pay⟩

end MacroFlankGateChart
end KS.Stability
