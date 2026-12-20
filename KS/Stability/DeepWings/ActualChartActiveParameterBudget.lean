import KS.Stability.DeepWings.ActualMacroParameterChartPrice
import KS.Stability.DeepWings.ActualGatedRelativeL1Bounds

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- Apply the scheduled parameter rates in the chart's exact active
geometry. The centered competitor bounds the actual selected phase
and the actual gate sits inside its relative L¹. -/
theorem actual_deep_wing_chart_active_parameter_budget
    {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ} {j:PhysicalFiniteHeightLayer φ hφ}
    (w:MacroFlankGateChart j) {h T B H B₁ Cŵ Cₘ Cl Cq : ℝ} (vp : 1≤w.V) (lu:w.l≤w.u)
    (hp:0<h) (wide:40*h*w.V≤w.rad) (rad : w.rad=h*w.V*w.V^(1/12000:ℝ))
    (cp:0≤Cq) (cw:0≤Cŵ) (cm:0≤Cₘ)
    (ap:0<w.start) (span:j.u+9*h*w.V≤j.v-9*h*w.V)
    (Φ ξ mL mR:ℝ→ℝ) (cf:Continuous Φ)
    (comp:MacroFlankGateComparison j Φ w.Y mL mR w.s w.l w.u w.V h T w.rad B H) :
    let V := w.V
    let r := w.rad
    let S₀ := 2*V^(1-1/24000:ℝ)
    let g := fun t=>macroFlankAmplitudeGate w.floor (w.A t)
    let a := fun t=>max (w.floor/4) (w.A t)
    let U := physicalKSHeightSlope φ hφ
    let S := fun q t x=>w.mid t+a t*Φ ((a t)^(1/3:ℝ)*(x-q))
    let Ψ := fun t=>macroFlankShapeCutoff r (w.lab t)
    let X := fun t=>g t*(∫ x in w.pre..w.post,(Ψ t x)^2*|U t x-S (ξ t) t x|)
    let Q := w.spike h mL mR
    let C := max 1 B₁
    (∀ t∈Icc w.start w.stop,(∫ x in w.pre..w.post,(Ψ t x)^2)≤Cŵ*r) →
    (∀ t∈Icc w.start w.stop,∀ x∈Icc w.pre w.post,Ψ t x≠0 → |U t x-S (ξ t) t x|≤Cₘ*V) →
    (∀ t∈Ioo w.start w.stop,w.floor/2<w.A t → w.objective Φ (ξ t) t≤w.objective Φ (w.lab t) t) →
    (∀ᵐ t ∂volume.restrict (Ioc w.start w.stop),t∈Ioo w.start w.stop →
      |deriv w.mid t|+|deriv w.A t|≤Cl*V*S₀/r+Cq/r^2*Q t) →
    ∀ᵐ t ∂volume.restrict (Ioc w.start w.stop),t∈Ioo w.start w.stop →
      (|deriv w.mid t|+B₁*|deriv w.A t|)*X t≤
        w.price h ((2*Cŵ)*B+(C*Cl)^2)
          ((2*Cŵ)*(2+12*macroFlankKernelCap)+C*Cq*(Cₘ*Cŵ)) mL mR t := by
  intro V r S₀ g a U S Ψ X Q C wid cap good raw
  have Vp : 0<V := zero_lt_one.trans_le vp
  have rp : 0<r := w.rp
  have cd := w.box lu Vp.le
  have floorp : 0<w.floor := by unfold MacroFlankGateChart.floor; positivity
  let J := macroFlankGateMajorant j w.Y mL mR w.s V h r B
  have ηp := (deepWingAsymmetricCutoff_fields (ρ:=8*h*V) (W:=3*r/5)
    (by positivity) (by positivity) (by nlinarith only [wide,mul_pos hp Vp])).2.1
  have Qp (t : ℝ) : 0≤Q t :=
    add_nonneg (intervalIntegral.integral_nonneg span (fun _ _=>mul_nonneg (ηp _).1 (sq_nonneg _)))
      (intervalIntegral.integral_nonneg span (fun _ _=>mul_nonneg (ηp _).1 (sq_nonneg _)))
  filter_upwards [raw] with t er t'
  have tc := Ioo_subset_Icc_self t'
  have tp := ap.trans t'.1
  have gp (t : ℝ) : g t∈Icc (0:ℝ) 1 :=
    ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩
  have cψ : Continuous (Ψ t) := hLUnitBump.continuous.comp
    (continuous_const.mul (continuous_id.sub continuous_const))
  have cs : Continuous (S (ξ t) t) := continuous_const.add (continuous_const.mul
    (cf.comp (continuous_const.mul (continuous_id.sub continuous_const))))
  have cmp (pos : 0<g t) :
      (∫ x in w.pre..w.post,(Ψ t x)^2*(U t x-S (ξ t) t x)^2/2)≤J t := by
    have act : w.floor/2<w.A t := by
      by_contra! h
      have low : 2*w.A t/w.floor≤1:=(div_le_iff₀ floorp).2 (by linarith only [h])
      have gate0 : g t=0 := max_eq_left ((min_le_right ..).trans (sub_nonpos.mpr low))
      exact (ne_of_gt pos) gate0
    have same : a t=w.A t := max_eq_right (by linarith only [act,floorp])
    have pa : 0<a t := by rw [same];linarith only [act,floorp]
    let k := (a t)^(1/3:ℝ)
    have k3 : k^3=w.A t := by
      dsimp only [k]
      rw [←Real.rpow_natCast,←Real.rpow_mul pa.le]
      norm_num [same]
    have ref := comp.2.2.2 w.rp t tc k (Real.rpow_pos_of_pos pa _) k3.symm w.pre w.post cd
    have val : w.objective Φ (w.lab t) t≤J t := by
      change (∫ x in w.pre..w.post,
        (Ψ t x)^2*(U t x-(w.mid t+a t*Φ (k*(x-w.lab t))))^2/2)≤J t
      change (∫ x in w.pre..w.post,
        (Ψ t x)^2*(U t x-(w.mid t+k^3*Φ (k*(x-w.lab t))))^2/2)≤J t at ref
      rw [k3,←same] at ref
      exact ref
    exact (good t t' act).trans val
  have Xp : 0≤X t := mul_nonneg (gp t).1
    (intervalIntegral.integral_nonneg cd (fun _ _=>mul_nonneg (sq_nonneg _) (abs_nonneg _)))
  have P := actual_deep_wing_gated_relative_L1_bounds φ hφ tp cd (mul_nonneg cw rp.le)
    (mul_nonneg cm Vp.le) (gp t) (comp.2.1 t tc) (Ψ t) (S (ξ t) t) cψ cs (wid t tc) (cap t tc) cmp
  exact actual_deep_wing_macro_parameter_chart_price w
    (τ:=t) (B:=B) (B₁:=B₁) (Cw:=2*Cŵ) (Cd:=Cₘ*Cŵ) (Cl:=Cl) (Cq:=Cq)
    vp rad cp (by positivity) Φ ξ mL mR Xp (Qp t)
    (P.1.trans_eq (by ring)) (P.2.trans_eq (by ring)) (er t')


end KS.Stability
