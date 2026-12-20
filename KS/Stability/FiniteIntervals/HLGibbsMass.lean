import KS.Stability.FiniteIntervals.ProtectedHLGibbsWeight
import Mathlib.MeasureTheory.Integral.Prod
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
private theorem lower_mass {a b c d k : ℝ} (f : ℝ → ℝ)
    (hac : a≤c) (hcd : c≤d) (hdb : d≤b) (hf : IntervalIntegrable f volume a b)
    (hpos : ∀ x∈Icc a b,0≤f x) (h : ∀ x∈Icc c d,k≤f x) :
    (d-c)*k ≤ ∫ x in a..b,f x := by
  have full := hac.trans (hcd.trans hdb)
  have sub : uIoc c d ⊆ uIoc a b := by rw [uIoc_of_le hcd,uIoc_of_le full]; exact Ioc_subset_Ioc hac hdb
  have L := intervalIntegral.integral_mono_on hcd intervalIntegrable_const (hf.mono_set' sub) h
  rw [intervalIntegral.integral_const,smul_eq_mul] at L
  exact L.trans (intervalIntegral.integral_mono_interval hac hcd hdb
    ((ae_restrict_mem measurableSet_Ioc).mono (fun x hx => hpos x (mem_Icc_of_Ioc hx))) hf)
theorem finite_HL_gibbs_mass (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p s x₀ r L temp K a b l h t y : ℝ) (hp : 0<temp)
    (ψ χ : ℝ → ℝ → ℝ)
    (hta : a≤t-temp) (htb : t+temp≤b) (hyl : l≤y-temp) (hyh : y+temp≤h) :
    let F := finiteProtectedHLSlowHeight φ hφ p s x₀ r L
    let W := finiteProtectedHLGibbsWeight ψ F χ temp
    ContinuousOn (Function.uncurry W) (Icc a b ×ˢ Icc l h) →
    (∀ τ∈Icc a b,∀ z∈Icc l h,0≤χ τ z) →
    (∀ τ∈Icc (t-temp) (t+temp),∀ z∈Icc (y-temp) (y+temp),
      χ τ z=1 ∧ -(K*temp)≤ψ τ z-F τ z) →
    4*temp^2*Real.exp (-K) ≤ ∫ τ in a..b,∫ z in l..h,W τ z := by
  intro F W cw hχ inner
  have tt : t-temp≤t+temp := by linarith
  have yy : y-temp≤y+temp := by linarith
  have ab := hta.trans (tt.trans htb)
  have lh := hyl.trans (yy.trans hyh)
  have I : Integrable (Function.uncurry W) ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc l h))) := by
    rw [Measure.prod_restrict,←Measure.volume_eq_prod]
    exact (cw.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have It : IntervalIntegrable (fun τ => ∫ z in l..h,W τ z) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ab]; simp only [intervalIntegral.integral_of_le lh]
    exact I.integral_prod_left
  have pos (τ) (hτ : τ∈Icc a b) (z) (hz : z∈Icc l h) : 0≤W τ z := mul_nonneg (Real.exp_pos _).le (hχ τ hτ z hz)
  have P := lower_mass (fun τ => ∫ z in l..h,W τ z) hta tt htb It
    (fun τ hτ => intervalIntegral.integral_nonneg lh (pos τ hτ))
    (k := ((y+temp)-(y-temp))*Real.exp (-K)) (by
      intro τ hτ
      have mem : τ∈Icc a b := ⟨hta.trans hτ.1,hτ.2.trans htb⟩
      have C : ContinuousOn (W τ) (Icc l h) := cw.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun z hz => ⟨mem,hz⟩)
      apply lower_mass _ hyl yy hyh (C.intervalIntegrable_of_Icc lh) (pos τ mem)
      intro z hz
      obtain ⟨eq,bd⟩ := inner τ hτ z hz
      change _≤Real.exp ((ψ τ z-F τ z)/temp)*χ τ z
      rw [eq,mul_one]
      exact Real.exp_le_exp.mpr ((le_div_iff₀ hp).mpr (by linarith only [bd])))
  linarith only [P]
end KS.Stability
