import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Real
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
namespace KS.Stability

/-- All visits of the same two ordered labels are charged to the
variation of one clipped distance on the real physical interval.
The clipping width may be strictly larger than the observation
width, so the active encounters avoid its equality level. -/
theorem actual_deep_wing_one_edge_clock {a b L W A ρ : ℝ} (ab : a≤b) (Lp : 0<L)
    (Wp : 0≤W) (_Ap : 0<A) (rp : 0≤ρ) (X Y : ℝ → ℝ) (Kx Ky : ℝ≥0)
    (xL : LipschitzWith Kx X) (yL : LipschitzWith Ky Y)
    (order : X a≤Y a ∧ X b≤Y b)
    (bad : Set ℝ) (bm : MeasurableSet bad) :
    let D := fun t => Y t-X t
    let μ := (volume : Measure ℝ).restrict (Ioc a b)
    (∀ᵐ t ∂μ,deriv D t≤D t/L+ρ) →
    (∀ᵐ t ∂μ,t∈bad → D t<W ∧ deriv D t≤-A) →
    A*μ.real bad≤W+(b-a)*(W/L+ρ) := by
  intro D μ base active
  let Z := fun t => min (D t) W
  let price := bad.indicator (fun _ : ℝ => A)
  let N := W/L+ρ
  have Np : 0≤N := add_nonneg (div_nonneg Wp Lp.le) rp
  have dL : LipschitzWith (Ky+Kx) D := yL.sub xL
  have zL : LipschitzWith (Ky+Kx) Z := dL.min_const W
  have zAC := zL.lipschitzOnWith.absolutelyContinuousOnInterval (a:=a) (b:=b)
  have time : ∀ᵐ t ∂μ,deriv Z t+price t≤N := by
    filter_upwards [base,active] with t bt act
    by_cases H : D t<W
    · have eq : Z=ᶠ[𝓝 t] D := ((dL.continuous.continuousAt).eventually_lt
          continuousAt_const H).mono (fun s hs => min_eq_left hs.le)
      rw [eq.deriv_eq]
      by_cases tb : t∈bad
      · rw [show price t=A from indicator_of_mem tb _]
        linarith only [(act tb).2,Np]
      · rw [show price t=0 from indicator_of_notMem tb _,add_zero]
        exact bt.trans (add_le_add (div_le_div_of_nonneg_right H.le Lp.le) le_rfl)
    · have eqW : Z t=W := min_eq_right (not_lt.mp H)
      have mx : IsLocalMax Z t := Eventually.of_forall (fun s => by rw [eqW]; exact min_le_right ..)
      have zz : deriv Z t=0 := mx.deriv_eq_zero
      have nb : t∉bad := fun ht => H (act ht).1
      rwa [zz,show price t=0 from indicator_of_notMem nb _,add_zero]
  have zI : Integrable (deriv Z) μ := by
    simpa only [intervalIntegrable_iff_integrableOn_Ioc_of_le ab,IntegrableOn] using zAC.intervalIntegrable_deriv
  have Q : μ Set.univ≠∞ := by
    dsimp only [μ]
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  let inst : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr Q⟩
  have pI : Integrable price μ := (integrable_const A).indicator bm
  have H := integral_mono_ae (zI.add pI) (integrable_const N) time
  change (∫ t,deriv Z t+price t ∂μ)≤_ at H
  rw [integral_add zI pI] at H
  have zp : (∫ t,deriv Z t ∂μ)=Z b-Z a := by
    rw [←intervalIntegral.integral_of_le ab]
    exact zAC.integral_deriv_eq_sub
  have p : (∫ t,price t ∂μ)=A*μ.real bad := by
    rw [show price=bad.indicator (fun _ : ℝ => A) from rfl,integral_indicator bm,integral_const,
      smul_eq_mul,measureReal_def,Measure.restrict_apply_univ,mul_comm]
    rfl
  have uμ : μ.real univ=b-a := by
    rw [measureReal_def]
    dsimp only [μ]
    rw [Measure.restrict_apply_univ,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr ab)]
  rw [zp,p,integral_const,smul_eq_mul,uμ] at H
  have l0 : 0≤Z b := le_min (sub_nonneg.mpr order.2) Wp
  have u0 : Z a≤W := min_le_right .. 
  change A*μ.real bad≤W+(b-a)*N
  linarith only [H,l0,u0]

end KS.Stability
