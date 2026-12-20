import KS.Stability.Estimates.ReceivingPureFlankWeakFlux
import KS.Stability.PhysicalSpace.TwoFlankWeight

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

/-- Identify the three weak logarithmic coefficients with the smooth
physical side weight and its true spatial derivatives. -/
theorem receiving_log_weight_weak_coefficients (w : ℝ → ℝ)
    (hw : ContDiff ℝ 2 w) (hPos : ∀ x,0<w x) (x : ℝ) :
    let b := fun y => -(Real.log (w y))/2
    let a := deriv b
    Real.exp (-2*b x)=w x ∧ -2*a x*w x=deriv w x ∧
      (2*deriv a x-4*(a x)^2)*w x=-deriv (deriv w) x := by
  intro b a
  have hw₁ : Differentiable ℝ w := hw.differentiable (by decide)
  have hw₂ : Differentiable ℝ (deriv w) :=
    ((show ContDiff ℝ ((1 : ℕ∞ω)+1) w from hw).deriv').differentiable (by decide)
  have ha (y : ℝ) : HasDerivAt b (-(deriv w y/w y)/2) y :=
    (((hw₁ y).hasDerivAt.log (hPos y).ne').neg).div_const 2
  have hA : a=fun y => -(deriv w y/w y)/2 := funext (fun y => (ha y).deriv)
  have hA₂ : deriv a x= -((deriv (deriv w) x*w x-deriv w x*deriv w x)/(w x)^2)/2 := by
    rw [hA]
    exact (((((hw₂ x).hasDerivAt).div ((hw₁ x).hasDerivAt) (hPos x).ne').neg).div_const 2).deriv
  refine ⟨?_,?_,?_⟩
  · have hb : -2*b x=Real.log (w x) := by dsimp only [b]; ring
    rw [hb,Real.exp_log (hPos x)]
  · rw [congrFun hA x]
    field_simp [(hPos x).ne']
  · rw [hA₂,congrFun hA x]
    field_simp [(hPos x).ne']
    ring

/-- Whole-cell reduction of the pure joint weak density, with the
actual side weight and its physical material pressure. -/
theorem actual_receiving_pure_flank_full_cell
    (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (r : ℝ) (hr : 0<r)
    {K r₀ r₁ : ℝ} (hK : 0<K) (h₀ : 0≤r₀) (h₁ : r₀<r₁)
    (hPos : 0<1-3*r₁^4/20) {t : ℝ} (ht : 0<t)
    (l u : ℝ) (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F)
    (hl : F l=0) (hu : F u=0) :
    let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁
    let U := physicalKSHeightSlope φ hφ t
    let b := fun x => -(Real.log (w t x))/2
    let a := deriv b
    let wt := fun x => deriv (fun s => w s x) t
    let m := fun x => deriv U x/2+
      (deriv (fun s => Real.log (w s x)) t+U x*deriv (fun y => Real.log (w t y)) x)/2
    let G := fun x => -(deriv (deriv F) x)*(w t x*deriv (deriv F) x+
      2*deriv (w t) x*deriv F x+deriv (deriv (w t)) x*F x)+
      deriv F x*(w t x*deriv F x+deriv (w t) x*F x)-U x*w t x*F x*deriv F x+
      wt x*(F x)^2/2
    IntervalIntegrable G volume l u →
    (∫ x in l..u, linearizedHeightWeakJetDensity (b x) (a x) (deriv a x) (m x)
      (F x) (deriv F x) (deriv (deriv F) x)) = ∫ x in l..u,G x := by
  intro w U b a wt m G hG
  have hw₂ : ContDiff ℝ 2 (w t) := (physicalTwoFlankWeight_space_contDiff φ hφ r hr hK r₀ r₁ ht).of_le
    (show (2 : ℕ∞ω)≤3 by norm_num)
  have hw₁ : ContDiff ℝ 1 (w t) := hw₂.of_le (by decide)
  have hU : ContDiff ℝ 1 U := (physicalKSHeightSlope_space_contDiff_four φ hφ ht).of_le (by decide)
  have hwP (x : ℝ) : 0<w t x := by
    obtain ⟨hL,hM,_⟩ := physicalTwoFlankWeight_bounds φ hφ r hr K h₀ h₁ hPos t x
    exact hL.trans_le hM
  let Flux := fun x => (deriv U x*w t x+U x*deriv (w t) x)*(F x)^2/2+
    U x*w t x*F x*deriv F x
  have hFlux : Continuous Flux := by
    have dU := (contDiff_one_iff_deriv.mp hU).2
    have dw := (contDiff_one_iff_deriv.mp hw₁).2
    have dF := (contDiff_one_iff_deriv.mp hF).2
    exact ((((dU.mul hw₁.continuous).add (hU.continuous.mul dw)).mul (hF.continuous.pow 2)).div_const 2).add (((hU.continuous.mul hw₁.continuous).mul hF.continuous).mul dF)
  have e (x : ℝ) : linearizedHeightWeakJetDensity (b x) (a x) (deriv a x) (m x)
      (F x) (deriv F x) (deriv (deriv F) x)=G x+Flux x := by
    obtain ⟨hb,ha,ha₁⟩ := receiving_log_weight_weak_coefficients (w t) hw₂ hwP x
    have htW := physicalTwoFlankWeight_time_differentiable_actual φ hφ r hr hK r₀ r₁ ht x
    have htLog := (htW.hasDerivAt.log (hwP x).ne').deriv
    have hxLog := (((hw₁.differentiable (by decide) x).hasDerivAt).log (hwP x).ne').deriv
    have hm : w t x*m x=(deriv U x*w t x+U x*deriv (w t) x+wt x)/2 := by
      change w t x*(deriv U x/2+(deriv (fun s => Real.log (w s x)) t+
        U x*deriv (fun y => Real.log (w t y)) x)/2)=_
      rw [htLog,hxLog]
      change w t x*(deriv U x/2+(wt x/(w t x)+U x*(deriv (w t) x/(w t x)))/2)=_
      field_simp [(hwP x).ne']
      ring
    exact receiving_pure_flank_pressure_flux (w t x) (deriv (w t) x) (deriv (deriv (w t)) x)
      (wt x) (U x) (deriv U x) (a x) (deriv a x) (F x) (deriv F x) (deriv (deriv F) x) (b x)
      hb ha ha₁ (m x) hm
  simp only [e]
  rw [intervalIntegral.integral_add hG (hFlux.intervalIntegrable l u)]
  rw [receiving_pure_flank_flux_integral U (w t) F l u hU hw₁ hF hl hu,add_zero]


end KS.Stability
