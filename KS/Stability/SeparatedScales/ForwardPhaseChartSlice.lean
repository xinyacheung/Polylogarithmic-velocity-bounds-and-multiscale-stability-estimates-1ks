import KS.Stability.SeparatedScales.ForwardPhaseChartFees
open Set Filter MeasureTheory
namespace KS.Stability.ForwardPhase
open RitzModeLedger
theorem physical_chart_slice {φ:H1} {hφ} {j:PhysicalFiniteHeightLayer φ hφ} (w:MacroFlankGateChart j)
    {Φ:ℝ→ℝ} {Ct C B J:ℝ} (F:FrozenReference Φ Ct) (bp:0≤B)
    (box:PhysicalShapeBox Φ C) (cost:PhysicalLowOrderCosts Φ J (19/200) B)
    {t h P f g:ℝ} (v1:1≤w.V) (_pp:0≤P) (tp:0<t)
    (hh:h=(w.V^(-(1/3:ℝ)))^4*w.V^(3/4:ℝ)) (rr:w.rad=h*w.V*w.V^(1/12000:ℝ)) (rv:w.rad≤w.V)
    (ml mr ξ:ℝ→ℝ) (sel:w.Selected Φ ξ) (ht:t∈Ioo w.start w.stop) (on:w.floor/2<w.A t):
    let U:=physicalKSHeightSlope φ hφ t
    let ψ:=macroFlankShapeCutoff w.rad (w.lab t)
    let k:=(w.A t)^(1/3:ℝ)
    let S:=fun x=>w.mid t+w.A t*Φ (k*(x-ξ t))
    let R:=U-S
    let Y:=ψ*R
    let g₀:=macroFlankAmplitudeGate w.floor (w.A t)
    let K:=(5*C*rankMoment Φ)^2/4
    let rank:=K*w.rad*w.V^(2-2/24000:ℝ)
    let core:=(12*36^2)*w.rad*(w.V^(1-1/24000:ℝ))^2
    let tr:=P*(w.V/w.rad)*(w.spike h ml mr t+core)
    let err:=w.price h (K+B+P*(12*36^2)+f) (P+g) ml mr t
    w.pre≤w.lab t-2*w.rad → w.lab t+2*w.rad≤w.post →
    (∀ x,|x-w.lab t|≤2*w.rad → |U x-j.speed|≤w.V) →
    (∀ x∈Icc w.pre w.post,|x-w.lab t|≤2*w.rad → |deriv U x|≤J*w.V^(4/3:ℝ)) →
    0≤tr → (∫ x in w.pre..w.post,deriv (fun y=>(ψ y)^2) x*(R x)^2*((S x-deriv w.lab t)/2+R x/3))≤tr →
    (|deriv w.mid t|+102*|deriv w.A t|)*(g₀*(∫ x in w.pre..w.post,(ψ x)^2*|R x|))≤w.price h f g ml mr t →
    (19/100:ℝ)*w.curvature Φ ξ t≤(∫ x in w.pre..w.post,(iteratedDeriv 2 Y x)^2+deriv S x*(Y x)^2/2)+rank ∧
    g₀*rawShapeFee ψ U S (w.mid t) (ξ t) k (deriv w.mid t) (deriv w.A t) (deriv w.lab t) rank w.pre w.post Φ≤err+g₀*((19/200)*w.curvature Φ ξ t):=by
  intro U ψ k S R Y gate K rank core tr err left right cap jet t0 T M
  have vp:=zero_lt_one.trans_le v1
  have fp:0<w.floor:=by unfold MacroFlankGateChart.floor;positivity
  have ap:0<w.A t:=by linarith
  have kp:0<k:=Real.rpow_pos_of_pos ap _
  have eq:k^3=w.A t:=by dsimp only [k];rw [←Real.rpow_natCast,←Real.rpow_mul ap.le];norm_num
  have maxa:max (w.floor/4) (w.A t)=w.A t:=max_eq_right (by linarith)
  have touch:=(sel.2.2.2 t ht on).1
  unfold MacroFlankGateChart.energy MacroFlankGateChart.objective at touch
  simp only [maxa] at touch
  let R₀:=(w.V^(-(1/3:ℝ)))^4*w.V^(3/4:ℝ)*w.V*w.V^(1/12000:ℝ)
  have rad:w.rad=R₀:=rr.trans (by rw [hh])
  have rp:0<R₀:=rad ▸ w.rp
  have Q:=physical_gate_slice (φ:=φ) (hφ:=hφ) (l:=w.pre) (r:=w.post) (t:=t) (frame:=j.speed) (mark:=w.lab t) (ξ:=ξ t)
    (dm:=deriv w.mid t) (da:=deriv w.A t) (speed:=deriv w.lab t)
    F bp box cost v1 kp tp (show 0≤gate from le_max_left ..) (show gate≤1 from max_le zero_le_one (min_le_left ..)) t0 rp
  dsimp only at Q
  dsimp only [R₀] at rad
  simp only [←rad,eq] at Q
  have χeq:(fun y=>(ψ y)^2)=ψ*ψ:=by funext y;exact sq _
  rw [χeq] at T
  have PQ:=Q left right rfl touch cap jet T
  refine ⟨PQ.1,?_⟩
  have combine:=chart_price_sum w (τ:=t) (B:=B) (P:=P) (f:=f) (g:=g) v1 (show 0≤K by dsimp only [K];positivity) rv ml mr (h:=h)
  have cost' := (add_le_add ((add_le_add (le_refl (rank+B*w.V^(3-2/24000:ℝ)+tr)) M).trans combine) (le_refl (gate*(19/200)*w.curvature Φ ξ t)))
  exact (PQ.2.trans cost').trans_eq (by rw [mul_assoc gate])
end KS.Stability.ForwardPhase
